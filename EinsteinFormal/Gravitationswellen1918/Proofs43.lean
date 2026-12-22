import EinsteinFormal.Gravitationswellen1918.Statements43
import EinsteinFormal.Gravitationswellen1918.Proofs42

/-!
# Proofs for *Über Gravitationswellen* (1918), § 5, leg 43

The six Props of `Statements43.lean`.

* Derivatives along an axis: `pdx` at the time is −i `pdc` (`pdx_three`); `pdc` and `pdx` are linear and obey the
  product rule where the fields are differentiable (`pdx_neg`, `pdc_const`, `pdx_const`, `pdc_add`, `pdc_mul`,
  `pdc_sum`, `pdc_neg`), continuous for C¹ fields (`continuous_pdc`); a function of t − x₁ has ∂/∂t its derivative
  (`pdc_tw`). For a C¹ field that is 0 outside the ball at every time the derivatives are integrable over space
  (`integrable_pdc`, `integrable_pdx`), a spatial derivative integrates to 0 (`vint_pdc_space`), and ∫ Σ_σ ∂F_σ/∂x_σ dV
  is d/dx₄ ∫F₄ dV (`vint_div`); `eqMatter165`.
* (31)–(33): the integrands are integrable for C¹ γ and continuous T with support in the ball (`integrable_pdc_mul`,
  `integrable_rhs31`); the right side of (33) is the integral of ∂γ/∂t at the origin times T (`rhs33_eq_int`), so
  (31) − (33) is ½ ∫ Σ (∂γ/∂t(x) − ∂γ/∂t(0)) T dV (`rhs31_sub_rhs33`) and is bounded through the Lipschitz constant
  of each entry (`norm_rhs31_sub_le`); `eq32`; for the wave γ₂₃ = γ₃₂ = b(t − x₁) (`waveTT0_entry`, `contDiff_tw`)
  the constant is sup |b″| by the mean value theorem; `eq33`.
* (34): ∂γ/∂t of the wave at the origin (`pdc_tw0`, `lit23_entry`, `waveTTp_entry`); with leg 42's ∫T_ij dV =
  ½ 𝔍̈_ij (`vint12`) the right side of (33) is ½ ∂γ₂₃/∂t 𝔍̈₂₃ for the wave, the pairs (2, 3) and (3, 2) each giving
  ¼ (`rhs33_waveTT0`), and ¼ for the entry 2, 3 alone (`rhs33_lit23`); ¼ Σ_ij for every field without
  4-components (`rhs33_spatial`) and ½ ḟ (𝔍̈₂₂ − 𝔍̈₃₃)/2 for γ₂₂ = −γ₃₃ = f (`rhs33_plus`); t₄₁/i of (9) from leg 42's
  `t9x_mw`; `eq34`. (34) integrated by the fundamental theorem of calculus (`eqIntegrate166`).
* (31): the inverse of −1 + εG with its exact remainder (`eq31_i`); the derivative of the inverse field,
  ∂g/∂x_c = −ε g ∂γ/∂x_c g, by the product rule on (−1 + εγ) g = 1 (`pdc_entry_mul`, `eq31_ii`); the limit of
  (right side)/ε² with an explicit bound |…| ≤ B|ε| for small ε, through the ℓ∞ operator norm on 4 × 4 arrays as a
  local instance of one section (`integrable_pdc_mulT`, `norm_entry_le`, `norm_le_sum_entries`, `exists_bound_mat`,
  `inv_bounds`, `eq31_iii`); `eq31`.
* Further lemmas: the hypotheses of `Eq31` (iii) hold for the wave of (34) with the explicit inverse `gwave`
  (`gwave_inv`, `one_sub_sq_ne`, `norm_eps_b_lt`, `gwave_contDiff`, `eq31_wave`); for b(s) = B sin ks the right side of
  (33) and the bound of `Eq33` (iii), a relative error of the order ka (`deriv_sinw`, `deriv2_sinw`, `eq33_sine`); the
  two types of p. 161 in (33): γ₂₃ = γ₃₂ = b on the system turned by 45° about x₁ gives what γ₂₂ = −γ₃₃ = b gives on the
  system itself with all ordered pairs, and half of it with the pair 2, 3 counted once (`q45`, `turnT`, `q45_orth`,
  `vint_comp_orth`, `vint_turnT`, `types_rhs33`); t₄₁/i = f′²/2ϰ > 0 for a real profile with f′ ≠ 0 and ϰ > 0, and −1/2ϰ
  for b(u) = i sin u at u = 0 (`wave_flux_pos`, `wave_flux_complex`); the sum of the squares of (16)'s array over the
  ordered pairs is twice the bracket, over the pairs counted once it is no multiple of it (`pairs_count`,
  `once_not_bracket`); `Eq31` (iv) is met by a family with the limit h′(t) ∫φ dV, not 0 where h′(t) ≠ 0 (`unif`, `gu22`,
  `gu23`, `gunif`, `φb`, `Tb`, `Tu`, `Tb_entry`, `gunif_inv`, `contDiff_t`, `gu_contDiff`, `pdc_t`, `φb_contDiff`,
  `φb_far`, `pdc_φb3`, `matEq_Tu`, `rhs31_unif`, `eq31_iv_witness`); for a system with T₂₃ + T₃₂ even under x ↦ −x the
  error of (33) for the sine wave is of the order (ka)² (`orthE_neg_one`, `neg_one_orth`, `integral_odd`,
  `eq33_even_sine`).
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)
open Matrix Finset Filter Topology MeasureTheory
open scoped ContDiff

namespace Einstein1918.Gravitationswellen

/-! ## Derivatives along an axis -/

theorem pdx_three (F : Pt → ℂ) (y : Pt) : pdx F 3 y = -Complex.I * pdc F 3 y := by simp [pdx]

theorem pdx_neg (F : Pt → ℂ) (c : Fin 4) (y : Pt) : pdx (fun z => -F z) c y = -pdx F c y := by
  unfold pdx pdc; rw [fderiv_fun_neg]; split_ifs <;> simp

theorem pdc_const (k : ℂ) (c : Fin 4) (y : Pt) : pdc (fun _ => k) c y = 0 := by simp [pdc]

theorem pdx_const (k : ℂ) (c : Fin 4) (y : Pt) : pdx (fun _ => k) c y = 0 := by
  unfold pdx; split_ifs <;> simp [pdc_const]

theorem pdc_add {F G : Pt → ℂ} {y : Pt} (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) (c : Fin 4) :
    pdc (fun z => F z + G z) c y = pdc F c y + pdc G c y := by
  simp only [pdc]; rw [fderiv_fun_add hF hG]; rfl

theorem pdc_mul {F G : Pt → ℂ} {y : Pt} (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) (c : Fin 4) :
    pdc (fun z => F z * G z) c y = pdc F c y * G y + F y * pdc G c y := by
  simp only [pdc]; rw [fderiv_fun_mul hF hG]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

theorem pdc_sum {ι : Type*} (s : Finset ι) {F : ι → Pt → ℂ} {y : Pt} (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) y)
    (c : Fin 4) : pdc (fun z => ∑ i ∈ s, F i z) c y = ∑ i ∈ s, pdc (F i) c y := by
  simp only [pdc]; rw [fderiv_fun_sum h]; simp

theorem pdc_neg (F : Pt → ℂ) (c : Fin 4) (y : Pt) : pdc (fun z => -F z) c y = -pdc F c y := by
  simp only [pdc]; rw [fderiv_fun_neg]; rfl

theorem continuous_pdc {F : Pt → ℂ} (hF : ContDiff ℝ 1 F) (c : Fin 4) : Continuous (pdc F c) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- ∂/∂t of g(t − x₁). -/
theorem pdc_tw (g : ℝ → ℂ) (y : Pt) (hg : DifferentiableAt ℝ g (y 3 - y 0)) :
    pdc (fun z : Pt => g (z 3 - z 0)) 3 y = deriv g (y 3 - y 0) := by
  have hp := pdx_tw g y hg 3
  rw [pdx_three] at hp
  have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  exact mul_left_cancel₀ hI (by rw [hp]; simp [cv])

/-! ## Integrals over space -/

theorem integrable_pdc {F : Pt → ℂ} {a : ℝ} (hF : ContDiff ℝ 1 F)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (c : Fin 4) (t : ℝ) :
    Integrable fun x : Sp => pdc F c (pt3 x t) := by
  simpa using integrable_w_pdc (w := fun _ => (1 : ℂ)) hF continuous_const hz c t

theorem integrable_pdx {F : Pt → ℂ} {a : ℝ} (hF : ContDiff ℝ 1 F)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (c : Fin 4) (t : ℝ) :
    Integrable fun x : Sp => pdx F c (pt3 x t) := by
  unfold pdx; split_ifs
  · exact (integrable_pdc hF hz 3 t).const_mul _
  · exact integrable_pdc hF hz c t

/-- ∫ ∂F/∂x_k dV = 0 for k = 1, 2, 3. -/
theorem vint_pdc_space {F : Pt → ℂ} {a : ℝ} (hF : ContDiff ℝ 1 F)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (k : Fin 3) (t : ℝ) :
    vint (pdc F k.castSucc) t = 0 := by
  have h := integral_mul_pdc (w := fun _ => (1 : ℂ)) hF contDiff_const hz t k k.castSucc rfl
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_mul, integral_zero, neg_zero] at h
  exact h

/-- ∫ Σ_σ ∂F_σ/∂x_σ dV = d/dx₄ ∫F₄ dV. -/
theorem vint_div {F : Fin 4 → Pt → ℂ} {a : ℝ} (hF : ∀ σ, ContDiff ℝ 1 (F σ))
    (hz : ∀ σ (x : Sp) (s : ℝ), a < ‖x‖ → F σ (pt3 x s) = 0) (t : ℝ) :
    vint (fun y => ∑ σ, pdx (F σ) σ y) t = dx4 (vint (F 3)) t := by
  simp only [vint]
  rw [integral_finsetSum _ fun σ _ => integrable_pdx (hF σ) (hz σ) σ t, Fin.sum_univ_four]
  have h0 := vint_pdc_space (hF 0) (hz 0) 0 t
  have h1 := vint_pdc_space (hF 1) (hz 1) 1 t
  have h2 := vint_pdc_space (hF 2) (hz 2) 2 t
  simp only [vint, Fin.castSucc_zero, Fin.castSucc_one] at h0 h1 h2
  have h2' : ∫ x : Sp, pdc (F 2) 2 (pt3 x t) = 0 := h2
  simp only [pdx, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
    ite_false, ite_true, h0, h1, h2', zero_add]
  rw [integral_const_mul, dx4_vint (hF 3) (hz 3)]; rfl

/-! ## The momentum-energy equation of matter -/

theorem eqMatter165 : EqMatter165 := by
  refine ⟨fun Tm Tl gup a hTm hz heq t => ?_, fun Tm Tl gup hg hTm => ?_⟩
  · have hpt : ∀ y, ∑ σ, pdx (Tm 3 σ) σ y
        = -(1 / 2) * ∑ ϱ, ∑ σ, pdx (fun z => gup z ϱ σ) 3 y * Tl ϱ σ y := fun y => by
      have := heq y; simp only [matEq] at this; linear_combination this
    have hi : dx4 (vint (Tm 3 3)) t
        = -(1 / 2) * vint (fun y => ∑ ϱ, ∑ σ, pdx (fun z => gup z ϱ σ) 3 y * Tl ϱ σ y) t := by
      rw [← vint_div (F := Tm 3) (hTm 3) (hz 3) t, ← vint_const_mul]; simp only [hpt]
    refine ⟨hi, ?_⟩
    have hs : (fun y => ∑ ϱ, ∑ σ, pdx (fun z => gup z ϱ σ) 3 y * Tl ϱ σ y)
        = fun y => -Complex.I * ∑ ϱ, ∑ σ, pdc (fun z => gup z ϱ σ) 3 y * Tl ϱ σ y := by
      funext y; simp only [pdx_three, Finset.mul_sum]; congr 1; funext ϱ; congr 1; funext σ; ring
    rw [hs, vint_const_mul, dx4] at hi
    have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
    exact mul_left_cancel₀ hI (by rw [hi]; ring)
  · have hT : ∀ μ σ y, Tm μ σ y = -Tl μ σ y := fun μ σ y => by
      rw [hTm, hg]; simp [Matrix.neg_apply, Matrix.one_apply]
    refine ⟨fun ρ hρ t => ?_, fun μ y => ?_⟩
    · simp only [vint, hT, hρ, neg_neg]
    · have hc : ∀ ϱ σ, (fun z => gup z ϱ σ) = fun _ => (-1 : Matrix (Fin 4) (Fin 4) ℂ) ϱ σ := fun ϱ σ => by
        funext z; rw [hg]
      have hm : ∀ σ, Tm μ σ = fun z => -Tl μ σ z := fun σ => funext (hT μ σ)
      simp only [matEq, divT, hc, pdx_const, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, hm, pdx_neg,
        Finset.sum_neg_distrib]

/-! ## (32), (33) -/

theorem integrable_pdc_mul {G T : Pt → ℂ} {a : ℝ} (hG : ContDiff ℝ 1 G) (hT : Continuous T)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → T (pt3 x s) = 0) (c : Fin 4) (t : ℝ) :
    Integrable fun x : Sp => pdc G c (pt3 x t) * T (pt3 x t) :=
  (continuous_slice ((continuous_pdc hG c).mul hT) t).integrable_of_hasCompactSupport
    (hasCompactSupport_slice (F := fun y => pdc G c y * T y) (a := a) (fun x s hx => by simp [hz x s hx]) t)

theorem integrable_rhs31 {γ : Pt → Matrix (Fin 4) (Fin 4) ℂ} {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ}
    (hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => γ z ϱ σ) (hT : ∀ ϱ σ, Continuous (T ϱ σ))
    (hz : ∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) (t : ℝ) :
    Integrable fun x : Sp => ∑ ϱ, ∑ σ, pdc (fun z => γ z ϱ σ) 3 (pt3 x t) * T ϱ σ (pt3 x t) :=
  integrable_finsetSum _ fun ϱ _ => integrable_finsetSum _ fun σ _ =>
    integrable_pdc_mul (hγ ϱ σ) (hT ϱ σ) (hz ϱ σ) 3 t

theorem rhs33_eq_int {γ : Pt → Matrix (Fin 4) (Fin 4) ℂ} {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ}
    (hT : ∀ ϱ σ, Continuous (T ϱ σ)) (hz : ∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) (t : ℝ) :
    rhs33 γ T t = 1 / 2 * ∫ x : Sp, ∑ ϱ, ∑ σ, pdc (fun z => γ z ϱ σ) 3 (pt3 0 t) * T ϱ σ (pt3 x t) := by
  simp only [rhs33, vint]
  rw [integral_finsetSum _ fun ϱ _ => integrable_finsetSum _ fun σ _ =>
    (integrable_slice (hT ϱ σ) (hz ϱ σ) t).const_mul _]
  congr 1; refine Finset.sum_congr rfl fun ϱ _ => ?_
  rw [integral_finsetSum _ fun σ _ => (integrable_slice (hT ϱ σ) (hz ϱ σ) t).const_mul _]
  exact Finset.sum_congr rfl fun σ _ => (integral_const_mul _ _).symm

theorem rhs31_sub_rhs33 {γ : Pt → Matrix (Fin 4) (Fin 4) ℂ} {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ}
    (hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => γ z ϱ σ) (hT : ∀ ϱ σ, Continuous (T ϱ σ))
    (hz : ∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) (t : ℝ) :
    rhs31 γ T t - rhs33 γ T t = 1 / 2 * ∫ x : Sp, ∑ ϱ, ∑ σ,
      (pdc (fun z => γ z ϱ σ) 3 (pt3 x t) - pdc (fun z => γ z ϱ σ) 3 (pt3 0 t)) * T ϱ σ (pt3 x t) := by
  rw [rhs33_eq_int hT hz t, rhs31, vint, ← mul_sub, ← integral_sub (integrable_rhs31 hγ hT hz t)
    (integrable_finsetSum _ fun ϱ _ => integrable_finsetSum _ fun σ _ =>
      (integrable_slice (hT ϱ σ) (hz ϱ σ) t).const_mul _)]
  congr 2; funext x; simp only [← Finset.sum_sub_distrib, sub_mul]

theorem norm_rhs31_sub_le {γ : Pt → Matrix (Fin 4) (Fin 4) ℂ} {T : Fin 4 → Fin 4 → Pt → ℂ} {a t : ℝ}
    (hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => γ z ϱ σ) (hT : ∀ ϱ σ, Continuous (T ϱ σ))
    (hz : ∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) (L : Fin 4 → Fin 4 → ℝ) (hL0 : ∀ ϱ σ, 0 ≤ L ϱ σ)
    (hL : ∀ ϱ σ (x : Sp), ‖x‖ ≤ a →
      ‖pdc (fun z => γ z ϱ σ) 3 (pt3 x t) - pdc (fun z => γ z ϱ σ) 3 (pt3 0 t)‖ ≤ L ϱ σ * ‖x‖) :
    ‖rhs31 γ T t - rhs33 γ T t‖ ≤ 1 / 2 * a * ∑ ϱ, ∑ σ, L ϱ σ * ∫ x : Sp, ‖T ϱ σ (pt3 x t)‖ := by
  rw [rhs31_sub_rhs33 hγ hT hz t, norm_mul]
  have hpt : ∀ x : Sp, ‖∑ ϱ, ∑ σ, (pdc (fun z => γ z ϱ σ) 3 (pt3 x t) - pdc (fun z => γ z ϱ σ) 3 (pt3 0 t))
      * T ϱ σ (pt3 x t)‖ ≤ ∑ ϱ, ∑ σ, a * L ϱ σ * ‖T ϱ σ (pt3 x t)‖ := fun x => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ϱ _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun σ _ => ?_))
    rw [norm_mul]
    by_cases h0 : T ϱ σ (pt3 x t) = 0
    · simp [h0]
    · have hx : ‖x‖ ≤ a := le_of_not_gt fun hx => h0 (hz ϱ σ x t hx)
      have := hL ϱ σ x hx
      calc _ ≤ L ϱ σ * ‖x‖ * ‖T ϱ σ (pt3 x t)‖ := by gcongr
        _ ≤ a * L ϱ σ * ‖T ϱ σ (pt3 x t)‖ := by
          rw [mul_comm a]; gcongr; exact hL0 ϱ σ
  have hint : ∀ ϱ σ, Integrable fun x : Sp => a * L ϱ σ * ‖T ϱ σ (pt3 x t)‖ := fun ϱ σ =>
    (integrable_slice (hT ϱ σ) (hz ϱ σ) t).norm.const_mul _
  have hle := norm_integral_le_of_norm_le (integrable_finsetSum _ fun ϱ _ => integrable_finsetSum _
    fun σ _ => hint ϱ σ) (Eventually.of_forall hpt)
  rw [integral_finsetSum _ fun ϱ _ => integrable_finsetSum _ fun σ _ => hint ϱ σ] at hle
  simp only [fun ϱ => integral_finsetSum (μ := volume) Finset.univ fun σ _ => hint ϱ σ, integral_const_mul] at hle
  calc ‖(1 / 2 : ℂ)‖ * _ ≤ 1 / 2 * ∑ ϱ, ∑ σ, a * L ϱ σ * ∫ x : Sp, ‖T ϱ σ (pt3 x t)‖ := by
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; gcongr
    _ = _ := by simp only [Finset.mul_sum]; ring_nf

theorem eq32 : Eq32 := by
  intro γw γv T a hw hv hT hz t
  have hd : ∀ ϱ σ y, pdc (fun z => (γw + γv) z ϱ σ) 3 y
      = pdc (fun z => γw z ϱ σ) 3 y + pdc (fun z => γv z ϱ σ) 3 y := fun ϱ σ y =>
    pdc_add ((hw ϱ σ).differentiable one_ne_zero y) ((hv ϱ σ).differentiable one_ne_zero y) 3
  refine ⟨?_, ?_⟩
  · simp only [rhs31, vint, hd, add_mul, Finset.sum_add_distrib]
    rw [integral_add (integrable_rhs31 hw hT hz t) (integrable_rhs31 hv hT hz t)]; ring
  · simp only [rhs33, hd, add_mul, Finset.sum_add_distrib]; ring

theorem waveTT0_entry (b : ℝ → ℂ) (ϱ σ : Fin 4) :
    (fun z => waveTT (fun _ => 0) b z ϱ σ)
      = if (ϱ = 1 ∧ σ = 2) ∨ (ϱ = 2 ∧ σ = 1) then fun z : Pt => b (z 3 - z 0) else fun _ => 0 := by
  fin_cases ϱ <;> fin_cases σ <;> funext z <;> simp [waveTT, aProper]

theorem contDiff_tw {n : ℕ∞} {b : ℝ → ℂ} (hb : ContDiff ℝ n b) : ContDiff ℝ n fun z : Pt => b (z 3 - z 0) :=
  hb.comp projV.contDiff

theorem eq33 : Eq33 := by
  refine ⟨fun γ T a t hT hz hc => ?_, fun γ T a L t hL0 hγ hT hz hL => ?_,
    fun b T a M₂ t hb hM hT hz => ?_⟩
  · rw [rhs33_eq_int hT hz t, rhs31, vint]; congr 2; funext x
    refine Finset.sum_congr rfl fun ϱ _ => Finset.sum_congr rfl fun σ _ => ?_
    by_cases hx : ‖x‖ ≤ a
    · rw [hc ϱ σ x hx]
    · simp [hz ϱ σ x t (lt_of_not_ge hx)]
  · have := norm_rhs31_sub_le hγ hT hz (fun _ _ => L) (fun _ _ => hL0) hL
    refine this.trans (le_of_eq ?_)
    simp only [Finset.mul_sum]; ring_nf
  · have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
    have hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => waveTT (fun _ => 0) b z ϱ σ := fun ϱ σ => by
      rw [waveTT0_entry]; split_ifs
      · exact contDiff_tw hb1
      · exact contDiff_const
    have hdb : Differentiable ℝ (deriv b) := by
      have h2 : ContDiff ℝ (1 + 1) b := by convert hb using 1; norm_num
      exact ((contDiff_succ_iff_deriv.1 h2).2.2).differentiable one_ne_zero
    have hM0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM 0)
    let L : Fin 4 → Fin 4 → ℝ := fun ϱ σ => if (ϱ = 1 ∧ σ = 2) ∨ (ϱ = 2 ∧ σ = 1) then M₂ else 0
    have hL : ∀ ϱ σ (x : Sp), ‖x‖ ≤ a → ‖pdc (fun z => waveTT (fun _ => 0) b z ϱ σ) 3 (pt3 x t)
        - pdc (fun z => waveTT (fun _ => 0) b z ϱ σ) 3 (pt3 0 t)‖ ≤ L ϱ σ * ‖x‖ := fun ϱ σ x _ => by
      rw [waveTT0_entry]; simp only [L]; split_ifs
      · rw [pdc_tw b _ (hb1.differentiable one_ne_zero _), pdc_tw b _ (hb1.differentiable one_ne_zero _)]
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv b) (s := Set.univ)
          (fun y _ => hdb y) (fun y _ => hM y) convex_univ (Set.mem_univ (t - 0)) (Set.mem_univ (t - x 0))
        simp only [pt3_three, pt3_zero] at hmv ⊢
        refine hmv.trans ?_
        gcongr
        have := PiLp.norm_apply_le x 0
        simpa [Real.norm_eq_abs, abs_sub_comm] using this
      · simp [pdc_const]
    have := norm_rhs31_sub_le hγ hT hz L (fun ϱ σ => by simp only [L]; split_ifs <;> simp [hM0]) hL
    refine this.trans (le_of_eq ?_)
    simp [L, Fin.sum_univ_four]; ring

/-! ## (34) and p. 166 -/

theorem pdc_tw0 (g : ℝ → ℂ) (t : ℝ) (hg : DifferentiableAt ℝ g t) :
    pdc (fun z : Pt => g (z 3 - z 0)) 3 (pt3 0 t) = deriv g t := by
  have ht : (pt3 0 t) 3 - (pt3 0 t) 0 = t := by simp [pt3]
  rw [pdc_tw g _ (by rw [ht]; exact hg), ht]

theorem lit23_entry (b : ℝ → ℂ) (ϱ σ : Fin 4) :
    (fun z => lit23 b z ϱ σ) = if ϱ = 1 ∧ σ = 2 then fun z : Pt => b (z 3 - z 0) else fun _ => 0 := by
  fin_cases ϱ <;> fin_cases σ <;> funext z <;> simp [lit23]

theorem waveTTp_entry (f : ℝ → ℂ) (ϱ σ : Fin 4) :
    (fun z => waveTT f (fun _ => 0) z ϱ σ)
      = if ϱ = 1 ∧ σ = 1 then (fun z : Pt => f (z 3 - z 0))
        else if ϱ = 2 ∧ σ = 2 then (fun z : Pt => -f (z 3 - z 0)) else fun _ => 0 := by
  fin_cases ϱ <;> fin_cases σ <;> funext z <;> simp [waveTT, aProper]

section iso
variable {T : Fin 4 → Fin 4 → Pt → ℂ} {ρ : Pt → ℝ} {a : ℝ} (hT : isoSys T a) (hd : ∀ μ y, divT T μ y = 0)
  (hρ : ∀ y, T 3 3 y = -(ρ y : ℂ))
include hT hd hρ

theorem vint12 (t : ℝ) : vint (T 1 2) t = ((1 / 2 * deriv (deriv (Jm ρ 1 2)) t : ℝ) : ℂ) :=
  eq22_ij hT hd hρ 1 2 t

theorem rhs33_waveTT0 (b : ℝ → ℂ) (t : ℝ) (hb : DifferentiableAt ℝ b t) :
    rhs33 (waveTT (fun _ => 0) b) T t = 1 / 2 * deriv b t * ((deriv (deriv (Jm ρ 1 2)) t : ℝ) : ℂ) := by
  have h21 : T 2 1 = T 1 2 := hT.2.1 2 1
  simp only [rhs33, waveTT0_entry, Fin.sum_univ_four]
  simp [pdc_const, pdc_tw0 b t hb, h21, vint12 hT hd hρ t]
  ring

theorem rhs33_lit23 (b : ℝ → ℂ) (t : ℝ) (hb : DifferentiableAt ℝ b t) :
    rhs33 (lit23 b) T t = 1 / 4 * deriv b t * ((deriv (deriv (Jm ρ 1 2)) t : ℝ) : ℂ) := by
  simp only [rhs33, lit23_entry, Fin.sum_univ_four]
  simp [pdc_const, pdc_tw0 b t hb, vint12 hT hd hρ t]
  ring

theorem rhs33_spatial (γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (hγ : ∀ z μ, γ z μ 3 = 0 ∧ γ z 3 μ = 0) (t : ℝ) :
    rhs33 γ T t = 1 / 4 * ∑ i : Fin 3, ∑ j : Fin 3, pdc (fun z => γ z i.castSucc j.castSucc) 3 (pt3 0 t)
      * ((deriv (deriv (Jm ρ i j)) t : ℝ) : ℂ) := by
  have h3 : ∀ μ, (fun z => γ z μ (Fin.last 3)) = fun _ => 0 := fun μ => funext fun z => (hγ z μ).1
  have h3' : ∀ μ, (fun z => γ z (Fin.last 3) μ) = fun _ => 0 := fun μ => funext fun z => (hγ z μ).2
  simp only [rhs33, Fin.sum_univ_castSucc (n := 3), h3, h3', pdc_const, zero_mul, add_zero,
    Finset.sum_const_zero, eq22_ij hT hd hρ]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem rhs33_plus (f : ℝ → ℂ) (t : ℝ) (hf : DifferentiableAt ℝ f t) :
    rhs33 (waveTT f (fun _ => 0)) T t
      = 1 / 2 * deriv f t * ((deriv (deriv (Jm ρ 1 1)) t - deriv (deriv (Jm ρ 2 2)) t : ℝ) : ℂ) / 2 := by
  have h11 : vint (T 1 1) t = ((1 / 2 * deriv (deriv (Jm ρ 1 1)) t : ℝ) : ℂ) := eq22_ij hT hd hρ 1 1 t
  have h22 : vint (T 2 2) t = ((1 / 2 * deriv (deriv (Jm ρ 2 2)) t : ℝ) : ℂ) := eq22_ij hT hd hρ 2 2 t
  simp only [rhs33, waveTTp_entry, Fin.sum_univ_four]
  simp [pdc_const, pdc_neg, pdc_tw0 f t hf, h11, h22]
  ring

end iso

theorem eq34 : Eq34 := by
  refine ⟨fun B => ?_, fun b z => ⟨?_, fun μ ν h => ?_⟩, fun b κ y hb => ?_, fun T ρ a hT hd hρ t =>
    ⟨fun b hb => ⟨rhs33_waveTT0 hT hd hρ b t hb, rhs33_lit23 hT hd hρ b t hb, fun z => ⟨?_, ?_⟩⟩,
      fun γ hγ => rhs33_spatial hT hd hρ γ hγ t, fun f hf => rhs33_plus hT hd hρ f t hf⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [prime3x, aProper, delta, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [waveTT, aProper]
  · fin_cases μ <;> fin_cases ν <;> simp [waveTT, aProper] at h ⊢
  · have hM : ∀ α β, DifferentiableAt ℝ (fun s => aProper 0 (b s) α β) (y 3 - y 0) := fun α β => by
      fin_cases α <;> fin_cases β <;> simp [aProper, hb]
    have h := t9x_mw (fun s => aProper 0 (b s)) κ y hM 3 0
    have hw : waveTT (fun _ => 0) b = fun z => aProper 0 (b (z 3 - z 0)) := rfl
    rw [hw, h]
    simp [Fin.sum_univ_four, aProper, cv]
    field_simp
    simp only [Complex.I_sq]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [waveTT, aProper, lit23]
  · constructor
    · intro h
      have := congrFun (congrFun h 2) 1
      simpa [lit23] using this
    · intro h; ext i j; fin_cases i <;> fin_cases j <;> simp [lit23, h]

theorem eqIntegrate166 : EqIntegrate166 := by
  intro T ρ a hT hd hρ b E hb hE t₀ t₁
  have hbd : ∀ t, DifferentiableAt ℝ b t := fun t => hb.differentiable one_ne_zero t
  have hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => waveTT (fun _ => 0) b z ϱ σ := fun ϱ σ => by
    rw [waveTT0_entry]; split_ifs
    · exact contDiff_tw hb
    · exact contDiff_const
  have hpt : Continuous fun t : ℝ => pt3 0 t := continuous_pt3.comp (continuous_const.prodMk continuous_id)
  have hv : ∀ ϱ σ, Continuous fun t => vint (T ϱ σ) t := fun ϱ σ =>
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_sint (isoSys_one hT ϱ σ) (hT.2.2 ϱ σ) t).continuousAt
  have hcont : Continuous fun t => rhs33 (waveTT (fun _ => 0) b) T t := by
    simp only [rhs33]
    exact continuous_const.mul (continuous_finsetSum _ fun ϱ _ => continuous_finsetSum _ fun σ _ =>
      ((continuous_pdc (hγ ϱ σ) 3).comp hpt).mul (hv ϱ σ))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hE t) (hcont.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun t _ => rhs33_waveTT0 hT hd hρ b t (hbd t)

/-! ## (31) -/

theorem eq31_i (G : Matrix (Fin 4) (Fin 4) ℂ) (ε : ℂ) (h : IsUnit (-1 + ε • G).det) :
    (-1 + ε • G)⁻¹ = -1 - ε • G + ε ^ 2 • (G * G * (-1 + ε • G)⁻¹) := by
  have hAi : (-1 + ε • G) * (-1 + ε • G)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  have hc : (-1 + ε • G) * (G * G) = G * G * (-1 + ε • G) := by
    simp only [add_mul, mul_add, neg_mul, one_mul, mul_neg, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc]
  apply Matrix.inv_eq_right_inv
  rw [mul_add, mul_smul_comm, ← mul_assoc, hc,
    show G * G * (-1 + ε • G) * (-1 + ε • G)⁻¹ = G * G * ((-1 + ε • G) * (-1 + ε • G)⁻¹) from mul_assoc _ _ _,
    hAi, mul_one]
  simp only [mul_sub, add_mul, neg_mul, one_mul, mul_neg, mul_one, smul_mul_assoc, mul_smul_comm]
  module

theorem pdc_entry_mul (γ g : Pt → Matrix (Fin 4) (Fin 4) ℂ) (ε : ℝ) (hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => γ z ϱ σ)
    (hg : ∀ ϱ σ, ContDiff ℝ 1 fun z => g z ϱ σ) (c : Fin 4) (y : Pt) (ϱ σ : Fin 4) :
    pdc (fun z => ((-1 + (ε : ℂ) • γ z) * g z) ϱ σ) c y
      = ((ε : ℂ) • Matrix.of (fun α β => pdc (fun z => γ z α β) c y) * g y
        + (-1 + (ε : ℂ) • γ y) * Matrix.of (fun α β => pdc (fun z => g z α β) c y)) ϱ σ := by
  have hγd : ∀ α β, DifferentiableAt ℝ (fun z => γ z α β) y := fun α β => (hγ α β).differentiable one_ne_zero y
  have hgd : ∀ α β, DifferentiableAt ℝ (fun z => g z α β) y := fun α β => (hg α β).differentiable one_ne_zero y
  have hfun : (fun z => ((-1 + (ε : ℂ) • γ z) * g z) ϱ σ)
      = fun z => ∑ k, (-(1 : Matrix (Fin 4) (Fin 4) ℂ) ϱ k + (ε : ℂ) * γ z ϱ k) * g z k σ := by
    funext z; simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  have hd : ∀ k, DifferentiableAt ℝ (fun z => -(1 : Matrix (Fin 4) (Fin 4) ℂ) ϱ k + (ε : ℂ) * γ z ϱ k) y :=
    fun k => (differentiableAt_const _).add ((differentiableAt_const _).mul (hγd ϱ k))
  rw [hfun, pdc_sum (F := fun k z => (-(1 : Matrix (Fin 4) (Fin 4) ℂ) ϱ k + (ε : ℂ) * γ z ϱ k) * g z k σ)
    Finset.univ (fun k _ => (hd k).mul (hgd k σ)) c]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpk : pdc (fun z => -(1 : Matrix (Fin 4) (Fin 4) ℂ) ϱ k + (ε : ℂ) * γ z ϱ k) c y
      = (ε : ℂ) * pdc (fun z => γ z ϱ k) c y := by
    simp only [pdc]; rw [fderiv_const_add, fderiv_const_mul (hγd ϱ k)]; rfl
  rw [pdc_mul (hd k) (hgd k σ), hpk]

theorem eq31_ii (γ g : Pt → Matrix (Fin 4) (Fin 4) ℂ) (ε : ℝ) (hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => γ z ϱ σ)
    (hg : ∀ ϱ σ, ContDiff ℝ 1 fun z => g z ϱ σ) (hinv : ∀ y, (-1 + (ε : ℂ) • γ y) * g y = 1) (c : Fin 4) (y : Pt)
    (ϱ σ : Fin 4) :
    pdc (fun z => g z ϱ σ) c y = -(ε : ℂ) * (g y * Matrix.of (fun α β => pdc (fun z => γ z α β) c y) * g y) ϱ σ := by
  set Γ := Matrix.of (fun α β => pdc (fun z => γ z α β) c y) with hΓ
  set D := Matrix.of (fun α β => pdc (fun z => g z α β) c y) with hD
  have h0 : (ε : ℂ) • Γ * g y + (-1 + (ε : ℂ) • γ y) * D = 0 := by
    ext α β
    rw [← pdc_entry_mul γ g ε hγ hg c y α β]
    have : (fun z => ((-1 + (ε : ℂ) • γ z) * g z) α β) = fun _ => (1 : Matrix (Fin 4) (Fin 4) ℂ) α β := by
      funext z; rw [hinv z]
    rw [this, pdc_const]; rfl
  have hl : g y * (-1 + (ε : ℂ) • γ y) = 1 := mul_eq_one_comm.1 (hinv y)
  have hDe : D = -((ε : ℂ) • (g y * Γ * g y)) := by
    calc D = g y * ((-1 + (ε : ℂ) • γ y) * D) := by rw [← mul_assoc, hl, one_mul]
      _ = g y * (-((ε : ℂ) • Γ * g y)) := by rw [eq_neg_of_add_eq_zero_right h0]
      _ = _ := by rw [mul_neg, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
  have := congrFun (congrFun hDe ϱ) σ
  simp only [hD, Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [this]; ring

theorem integrable_pdc_mulT {G : Pt → ℂ} {T S : Pt → ℂ} {a : ℝ} (hG : ContDiff ℝ 1 G) (hT : Continuous T)
    (hS : Continuous S) (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → T (pt3 x s) = 0 ∧ S (pt3 x s) = 0) (ε : ℝ) (t : ℝ) :
    Integrable fun x : Sp => pdc G 3 (pt3 x t) * ((ε : ℂ) * T (pt3 x t) + (ε : ℂ) ^ 2 * S (pt3 x t)) :=
  integrable_pdc_mul (T := fun y => (ε : ℂ) * T y + (ε : ℂ) ^ 2 * S y) (a := a) hG
    ((continuous_const.mul hT).add (continuous_const.mul hS)) (fun x s hx => by simp [(hz x s hx).1, (hz x s hx).2])
    3 t

section limit

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedAlgebra Matrix.linfty_opNormOneClass

theorem norm_entry_le (A : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ k, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ k, ‖A i k‖₊ ≤ Finset.univ.sup fun i => ∑ k, ‖A i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖A i k‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

theorem norm_le_sum_entries (A : Matrix (Fin 4) (Fin 4) ℂ) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ ∑ i, ∑ j, ‖A i j‖₊ :=
    Finset.sup_le fun i _ =>
      Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖₊) (fun _ _ => zero_le) (Finset.mem_univ i)
  exact_mod_cast this

theorem exists_bound_mat {F : Pt → Matrix (Fin 4) (Fin 4) ℂ} (hF : ∀ i j, Continuous fun y => F y i j)
    {K : Set Sp} (hK : IsCompact K) (t : ℝ) : ∃ M, 0 ≤ M ∧ ∀ x ∈ K, ‖F (pt3 x t)‖ ≤ M := by
  have : ∀ i j, ∃ C, ∀ x ∈ K, ‖F (pt3 x t) i j‖ ≤ C := fun i j =>
    hK.exists_bound_of_continuousOn (continuous_slice (hF i j) t).continuousOn
  choose C hC using this
  refine ⟨∑ i, ∑ j, |C i j|, by positivity, fun x hx => (norm_le_sum_entries _).trans ?_⟩
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hC i j x hx).trans (le_abs_self _)

theorem inv_bounds {G g Γ : Matrix (Fin 4) (Fin 4) ℂ} {ε M M₁ : ℝ} (hinv : (-1 + (ε : ℂ) • G) * g = 1)
    (hG : ‖G‖ ≤ M) (hΓ : ‖Γ‖ ≤ M₁) (hε : |ε| * M ≤ 1 / 2) :
    ‖g‖ ≤ 2 ∧ ‖g * Γ * g - Γ‖ ≤ 6 * |ε| * M * M₁ := by
  have h1 : -g + (ε : ℂ) • (G * g) = 1 := by rw [← hinv, add_mul, neg_mul, one_mul, smul_mul_assoc]
  have hp : g + 1 = (ε : ℂ) • (G * g) := by rw [← h1]; abel
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hG
  have hn1 : ‖g + 1‖ ≤ |ε| * M * ‖g‖ := by
    rw [hp, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    gcongr
    exact (norm_mul_le _ _).trans (by gcongr)
  have hg2 : ‖g‖ ≤ 2 := by
    have : ‖g‖ ≤ ‖g + 1‖ + ‖(1 : Matrix (Fin 4) (Fin 4) ℂ)‖ := by
      simpa using norm_sub_le (g + 1) (1 : Matrix (Fin 4) (Fin 4) ℂ)
    rw [norm_one] at this
    nlinarith [norm_nonneg g]
  have hn1' : ‖g + 1‖ ≤ 2 * |ε| * M :=
    calc ‖g + 1‖ ≤ |ε| * M * ‖g‖ := hn1
      _ ≤ |ε| * M * 2 := by gcongr
      _ = 2 * |ε| * M := by ring
  refine ⟨hg2, ?_⟩
  have hX : g * Γ * g - Γ = (g + 1) * Γ * g - Γ * (g + 1) := by noncomm_ring
  rw [hX]
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans hΓ
  calc ‖(g + 1) * Γ * g - Γ * (g + 1)‖ ≤ ‖g + 1‖ * ‖Γ‖ * ‖g‖ + ‖Γ‖ * ‖g + 1‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul₃_le) (norm_mul_le _ _))
    _ ≤ (2 * |ε| * M) * M₁ * 2 + M₁ * (2 * |ε| * M) := by gcongr
    _ = 6 * |ε| * M * M₁ := by ring

theorem eq31_iii (γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (T S : Fin 4 → Fin 4 → Pt → ℂ)
    (gup : ℝ → Pt → Matrix (Fin 4) (Fin 4) ℂ) (a ε₀ : ℝ) (hε₀ : 0 < ε₀) (hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => γ z ϱ σ)
    (hT : ∀ ϱ σ, Continuous (T ϱ σ)) (hS : ∀ ϱ σ, Continuous (S ϱ σ))
    (hz : ∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0 ∧ S ϱ σ (pt3 x s) = 0)
    (hgup : ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
      (∀ ϱ σ, ContDiff ℝ 1 fun z => gup ε z ϱ σ) ∧ ∀ y, (-1 + (ε : ℂ) • γ y) * gup ε y = 1) (t : ℝ) :
    Tendsto (fun ε : ℝ => -(1 / 2) * vint (fun y => ∑ ϱ, ∑ σ, pdc (fun z => gup ε z ϱ σ) 3 y
        * ((ε : ℂ) * T ϱ σ y + (ε : ℂ) ^ 2 * S ϱ σ y)) t / (ε : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (rhs31 γ T t)) := by
  set K := Metric.closedBall (0 : Sp) a with hKdef
  have hK : IsCompact K := isCompact_closedBall 0 a
  have hfar : ∀ x : Sp, x ∉ K → a < ‖x‖ := fun x hx => by
    simpa [hKdef, Metric.mem_closedBall, dist_zero_right, not_le] using hx
  obtain ⟨M, hM0, hM⟩ := exists_bound_mat (F := γ) (fun i j => (hγ i j).continuous) hK t
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_bound_mat (F := fun y => Matrix.of fun α β => pdc (fun z => γ z α β) 3 y)
    (fun i j => continuous_pdc (hγ i j) 3) hK t
  have hTS : ∀ ϱ σ, ∃ c, ∀ x ∈ K, ‖T ϱ σ (pt3 x t)‖ ≤ c ∧ ‖S ϱ σ (pt3 x t)‖ ≤ c := fun ϱ σ => by
    obtain ⟨c1, h1⟩ := hK.exists_bound_of_continuousOn (continuous_slice (hT ϱ σ) t).continuousOn
    obtain ⟨c2, h2⟩ := hK.exists_bound_of_continuousOn (continuous_slice (hS ϱ σ) t).continuousOn
    exact ⟨max c1 c2, fun x hx => ⟨(h1 x hx).trans (le_max_left _ _), (h2 x hx).trans (le_max_right _ _)⟩⟩
  choose c hc using hTS
  set C := ∑ ϱ, ∑ σ, |c ϱ σ| with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hcC : ∀ ϱ σ, c ϱ σ ≤ C := fun ϱ σ =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun σ => |c ϱ σ|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ σ)).trans (Finset.single_le_sum (f := fun ϱ => ∑ σ, |c ϱ σ|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ ϱ)))
  set C₂ := 16 * (12 * M * M₁ * C + M₁ * C) with hC₂
  set B := 1 / 2 * (C₂ * (volume K).toReal) with hB
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ → |ε| * M ≤ 1 / 2 → |ε| ≤ 1 →
      ‖-(1 / 2) * vint (fun y => ∑ ϱ, ∑ σ, pdc (fun z => gup ε z ϱ σ) 3 y
        * ((ε : ℂ) * T ϱ σ y + (ε : ℂ) ^ 2 * S ϱ σ y)) t / (ε : ℂ) ^ 2 - rhs31 γ T t‖ ≤ B * |ε| := by
    intro ε hε0 hεε₀ hεM hε1
    obtain ⟨hgC, hginv⟩ := hgup ε hε0 hεε₀
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0
    set I : Sp → ℂ := fun x => ∑ ϱ, ∑ σ, pdc (fun z => gup ε z ϱ σ) 3 (pt3 x t)
      * ((ε : ℂ) * T ϱ σ (pt3 x t) + (ε : ℂ) ^ 2 * S ϱ σ (pt3 x t)) with hI
    set J : Sp → ℂ := fun x => ∑ ϱ, ∑ σ, pdc (fun z => γ z ϱ σ) 3 (pt3 x t) * T ϱ σ (pt3 x t) with hJ
    have hIi : Integrable I := integrable_finsetSum _ fun ϱ _ => integrable_finsetSum _ fun σ _ =>
      integrable_pdc_mulT (hgC ϱ σ) (hT ϱ σ) (hS ϱ σ) (hz ϱ σ) ε t
    have hJi : Integrable J := integrable_rhs31 hγ hT (fun ϱ σ x s hx => (hz ϱ σ x s hx).1) t
    set D : Sp → ℂ := fun x => -(1 / (ε : ℂ) ^ 2) * I x - J x with hDdef
    have hDi : Integrable D := (hIi.const_mul _).sub hJi
    have hexpr : -(1 / 2) * vint (fun y => ∑ ϱ, ∑ σ, pdc (fun z => gup ε z ϱ σ) 3 y
        * ((ε : ℂ) * T ϱ σ y + (ε : ℂ) ^ 2 * S ϱ σ y)) t / (ε : ℂ) ^ 2 - rhs31 γ T t = 1 / 2 * ∫ x, D x := by
      have hvI : vint (fun y => ∑ ϱ, ∑ σ, pdc (fun z => gup ε z ϱ σ) 3 y
          * ((ε : ℂ) * T ϱ σ y + (ε : ℂ) ^ 2 * S ϱ σ y)) t = ∫ x, I x := rfl
      have hvJ : rhs31 γ T t = 1 / 2 * ∫ x, J x := rfl
      have hDint : ∫ x, D x = -(1 / (ε : ℂ) ^ 2) * (∫ x, I x) - ∫ x, J x := by
        rw [← integral_const_mul, ← integral_sub (hIi.const_mul _) hJi]
      rw [hvI, hvJ, hDint]
      ring
    rw [hexpr]
    set Γ : Sp → Matrix (Fin 4) (Fin 4) ℂ := fun x => Matrix.of fun α β => pdc (fun z => γ z α β) 3 (pt3 x t)
    have hDpt : ∀ x, D x = ∑ ϱ, ∑ σ, ((gup ε (pt3 x t) * Γ x * gup ε (pt3 x t) - Γ x) ϱ σ
        * ((ε : ℂ) ^ 0 * T ϱ σ (pt3 x t) + (ε : ℂ) * S ϱ σ (pt3 x t)) + Γ x ϱ σ * ((ε : ℂ) * S ϱ σ (pt3 x t))) := by
      intro x
      simp only [hDdef, hI, hJ, eq31_ii γ (gup ε) ε hγ hgC hginv, Γ, Matrix.sub_apply, Matrix.of_apply]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ϱ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      field_simp
      ring
    have hDb : ∀ x, ‖D x‖ ≤ K.indicator (fun _ => C₂ * |ε|) x := by
      intro x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, hDpt x]
        obtain ⟨hg2, hX⟩ := inv_bounds (hginv (pt3 x t)) (hM x hx) (hM₁ x hx) hεM
        have hterm : ∀ ϱ σ, ‖((gup ε (pt3 x t) * Γ x * gup ε (pt3 x t) - Γ x) ϱ σ
            * ((ε : ℂ) ^ 0 * T ϱ σ (pt3 x t) + (ε : ℂ) * S ϱ σ (pt3 x t)) + Γ x ϱ σ * ((ε : ℂ) * S ϱ σ (pt3 x t)))‖
            ≤ (12 * M * M₁ * C + M₁ * C) * |ε| := fun ϱ σ => by
          have hTb := (hc ϱ σ x hx).1.trans (hcC ϱ σ)
          have hSb := (hc ϱ σ x hx).2.trans (hcC ϱ σ)
          have hXe := (norm_entry_le _ ϱ σ).trans hX
          have hΓe : ‖Γ x ϱ σ‖ ≤ M₁ := (norm_entry_le _ ϱ σ).trans (hM₁ x hx)
          have hεn : ‖(ε : ℂ)‖ = |ε| := by rw [Complex.norm_real, Real.norm_eq_abs]
          have hTS' : ‖(ε : ℂ) ^ 0 * T ϱ σ (pt3 x t) + (ε : ℂ) * S ϱ σ (pt3 x t)‖ ≤ 2 * C := by
            refine (norm_add_le _ _).trans ?_
            rw [pow_zero, one_mul, norm_mul, hεn]
            nlinarith [abs_nonneg ε, norm_nonneg (S ϱ σ (pt3 x t))]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, hεn]
          calc _ ≤ (6 * |ε| * M * M₁) * (2 * C) + M₁ * (|ε| * C) := by gcongr
            _ = (12 * M * M₁ * C + M₁ * C) * |ε| := by ring
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ϱ _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun σ _ => hterm ϱ σ)).trans (le_of_eq ?_))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC₂]
        ring
      · rw [Set.indicator_of_notMem hx]
        have hTz : ∀ ϱ σ, T ϱ σ (pt3 x t) = 0 := fun ϱ σ => (hz ϱ σ x t (hfar x hx)).1
        have hSz : ∀ ϱ σ, S ϱ σ (pt3 x t) = 0 := fun ϱ σ => (hz ϱ σ x t (hfar x hx)).2
        simp [hDdef, hI, hJ, hTz, hSz]
    have hKi : Integrable (K.indicator fun _ => C₂ * |ε|) :=
      (integrableOn_const (hK.measure_lt_top.ne)).integrable_indicator measurableSet_closedBall
    have hle := norm_integral_le_of_norm_le hKi (Eventually.of_forall hDb)
    rw [integral_indicator_const _ measurableSet_closedBall] at hle
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, hB]
    calc 1 / 2 * ‖∫ x, D x‖ ≤ 1 / 2 * (volume.real K • (C₂ * |ε|)) := by gcongr
      _ = 1 / 2 * (C₂ * (volume K).toReal) * |ε| := by rw [smul_eq_mul, measureReal_def]; ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  refine ⟨min ε₀ (min (1 / (2 * (M + 1))) (min 1 (η / (B + 1)))), by positivity, fun {ε} hε hd => ?_⟩
  rw [Real.dist_eq, sub_zero] at hd
  have hε0 : ε ≠ 0 := hε
  have h1 : |ε| < ε₀ := hd.trans_le (min_le_left _ _)
  have h2 : |ε| < 1 / (2 * (M + 1)) := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : |ε| < 1 := hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : |ε| < η / (B + 1) := hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεM : |ε| * M ≤ 1 / 2 := by
    have : |ε| * (2 * (M + 1)) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at h2
    nlinarith [abs_nonneg ε]
  rw [dist_eq_norm]
  refine (key ε hε0 h1 hεM h3.le).trans_lt ?_
  have : B * |ε| ≤ B * (η / (B + 1)) := by gcongr
  refine this.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

end limit

theorem eq31 : Eq31 := by
  refine ⟨eq31_i, fun γ g ε hγ hg hinv c y ϱ σ => eq31_ii γ g ε hγ hg hinv c y ϱ σ,
    fun γ T S gup a ε₀ hε₀ hγ hT hS hz hgup t => ⟨eq31_iii γ T S gup a ε₀ hε₀ hγ hT hS hz hgup t, fun Tm hTm => ?_⟩⟩
  refine Tendsto.congr' ?_ (eq31_iii γ T S gup a ε₀ hε₀ hγ hT hS hz hgup t)
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε ≠ 0 := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε| < ε₀ := nhdsWithin_le_nhds (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with ε hε
    simpa [Real.dist_eq] using hε)
  filter_upwards [h1, h2] with ε hε hε'
  obtain ⟨hc, hs, he⟩ := hTm ε hε hε'
  rw [(eqMatter165.1 (Tm ε) _ (gup ε) a hc hs (fun y => he 3 y) t).2]

/-! ## `Eq31` (iii) is met by the wave of (34) -/

/-- The inverse of −1 + εγ for the wave γ₂₃ = γ₃₂ = b(t − x₁): with β = εb(t − x₁) the block of the entries 2, 3 is
−(1 − β²)⁻¹ [[1, β], [β, 1]], and the entries 1, 1 and 4, 4 are −1. -/
noncomputable def gwave (b : ℝ → ℂ) (ε : ℝ) (z : Pt) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1, 0, 0, 0;
     0, -1 / (1 - ((ε : ℂ) * b (z 3 - z 0)) ^ 2), -((ε : ℂ) * b (z 3 - z 0)) / (1 - ((ε : ℂ) * b (z 3 - z 0)) ^ 2), 0;
     0, -((ε : ℂ) * b (z 3 - z 0)) / (1 - ((ε : ℂ) * b (z 3 - z 0)) ^ 2), -1 / (1 - ((ε : ℂ) * b (z 3 - z 0)) ^ 2), 0;
     0, 0, 0, -1]

theorem gwave_inv (b : ℝ → ℂ) (ε : ℝ) (z : Pt) (h : 1 - ((ε : ℂ) * b (z 3 - z 0)) ^ 2 ≠ 0) :
    (-1 + (ε : ℂ) • waveTT (fun _ => 0) b z) * gwave b ε z = 1 := by
  have h' : 1 - (ε : ℂ) ^ 2 * b (z 3 - z 0) ^ 2 ≠ 0 := by rwa [mul_pow] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [waveTT, aProper, gwave, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    field_simp <;> ring

theorem one_sub_sq_ne {β : ℂ} (h : ‖β‖ < 1) : 1 - β ^ 2 ≠ 0 := by
  intro h0
  have h1 : β ^ 2 = 1 := by linear_combination -h0
  have : ‖β‖ ^ 2 = 1 := by rw [← norm_pow, h1, norm_one]
  nlinarith [norm_nonneg β]

theorem norm_eps_b_lt {b : ℝ → ℂ} {B ε : ℝ} (hB : ∀ s, ‖b s‖ ≤ B) (hε : |ε| < 1 / (B + 1)) (s : ℝ) :
    ‖(ε : ℂ) * b s‖ < 1 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |ε| * ‖b s‖ ≤ |ε| * B := mul_le_mul_of_nonneg_left (hB s) (abs_nonneg ε)
  have h2 : |ε| * B < 1 := by
    rw [lt_div_iff₀ (by linarith)] at hε
    nlinarith [abs_nonneg ε]
  linarith

theorem gwave_contDiff {b : ℝ → ℂ} {B ε : ℝ} (hb : ContDiff ℝ 1 b) (hB : ∀ s, ‖b s‖ ≤ B)
    (hε : |ε| < 1 / (B + 1)) (ϱ σ : Fin 4) : ContDiff ℝ 1 fun z => gwave b ε z ϱ σ := by
  have hw : ContDiff ℝ 1 fun z : Pt => (ε : ℂ) * b (z 3 - z 0) := contDiff_const.mul (contDiff_tw hb)
  have hd : ContDiff ℝ 1 fun z : Pt => 1 - ((ε : ℂ) * b (z 3 - z 0)) ^ 2 := contDiff_const.sub (hw.pow 2)
  have hne : ∀ z : Pt, 1 - ((ε : ℂ) * b (z 3 - z 0)) ^ 2 ≠ 0 := fun z => one_sub_sq_ne (norm_eps_b_lt hB hε _)
  have hi := hd.inv hne
  have h1 : ContDiff ℝ 1 fun z : Pt => -1 / (1 - ((ε : ℂ) * b (z 3 - z 0)) ^ 2) := by
    simpa [div_eq_mul_inv] using (contDiff_const (c := (-1 : ℂ))).mul hi
  have h2 : ContDiff ℝ 1 fun z : Pt => -((ε : ℂ) * b (z 3 - z 0)) / (1 - ((ε : ℂ) * b (z 3 - z 0)) ^ 2) := by
    simpa [div_eq_mul_inv] using hw.neg.mul hi
  fin_cases ϱ <;> fin_cases σ <;> simp [gwave] <;> first | exact contDiff_const | exact h1 | exact h2

/-- The hypotheses of `Eq31` (iii) hold for the wave γ₂₃ = γ₃₂ = b(t − x₁) with b C¹ and |b| ≤ B, with
ε₀ = 1/(B + 1) and the explicit inverse `gwave`; so its limit holds for this wave. -/
theorem eq31_wave {b : ℝ → ℂ} {B : ℝ} (hb : ContDiff ℝ 1 b) (hB : ∀ s, ‖b s‖ ≤ B)
    (T S : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ) (hT : ∀ ϱ σ, Continuous (T ϱ σ)) (hS : ∀ ϱ σ, Continuous (S ϱ σ))
    (hz : ∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0 ∧ S ϱ σ (pt3 x s) = 0) (t : ℝ) :
    Tendsto (fun ε : ℝ => -(1 / 2) * vint (fun y => ∑ ϱ, ∑ σ, pdc (fun z => gwave b ε z ϱ σ) 3 y
        * ((ε : ℂ) * T ϱ σ y + (ε : ℂ) ^ 2 * S ϱ σ y)) t / (ε : ℂ) ^ 2) (𝓝[≠] 0)
      (𝓝 (rhs31 (waveTT (fun _ => 0) b) T t)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => waveTT (fun _ => 0) b z ϱ σ := fun ϱ σ => by
    rw [waveTT0_entry]; split_ifs
    · exact contDiff_tw hb
    · exact contDiff_const
  exact (eq31.2.2 (waveTT (fun _ => 0) b) T S (gwave b) a (1 / (B + 1)) (by positivity) hγ hT hS hz
    (fun ε _ hε => ⟨gwave_contDiff hb hB hε, fun y => gwave_inv b ε y
      (one_sub_sq_ne (norm_eps_b_lt hB hε _))⟩) t).1

/-! ## `Eq33` (iii) for the wave b(s) = B sin ks -/

theorem deriv_sinw (B k : ℝ) :
    deriv (fun s => ((B * Real.sin (k * s) : ℝ) : ℂ)) = fun s => ((B * (k * Real.cos (k * s)) : ℝ) : ℂ) := by
  rw [deriv_ofReal_comp]; funext s
  have h : HasDerivAt (fun s => B * Real.sin (k * s)) (B * (Real.cos (k * s) * k)) s :=
    ((Real.hasDerivAt_sin (k * s)).comp s ((hasDerivAt_id s).const_mul k |>.congr_deriv (by ring))).const_mul B
  rw [h.deriv]; push_cast; ring

theorem deriv2_sinw (B k : ℝ) :
    deriv (deriv (fun s => ((B * Real.sin (k * s) : ℝ) : ℂ)))
      = fun s => ((-(B * k ^ 2 * Real.sin (k * s)) : ℝ) : ℂ) := by
  rw [deriv_sinw, deriv_ofReal_comp]; funext s
  have h : HasDerivAt (fun s => B * (k * Real.cos (k * s))) (B * (k * (-Real.sin (k * s) * k))) s :=
    (((Real.hasDerivAt_cos (k * s)).comp s ((hasDerivAt_id s).const_mul k |>.congr_deriv (by ring))).const_mul
      k).const_mul B
  rw [h.deriv]; push_cast; ring

/-- For b(s) = B sin ks: the right side of (33) is ½ Bk cos kt (∫T₂₃ + ∫T₃₂), and (31) differs from it by at most
½ a |B| k² (∫|T₂₃| + ∫|T₃₂|), so the relative error is of the order ka = 2πa/λ, the extent over the wavelength. -/
theorem eq33_sine (B k : ℝ) (T : Fin 4 → Fin 4 → Pt → ℂ) (a t : ℝ) (hT : ∀ ϱ σ, Continuous (T ϱ σ))
    (hz : ∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) :
    rhs33 (waveTT (fun _ => 0) (fun s => ((B * Real.sin (k * s) : ℝ) : ℂ))) T t
        = 1 / 2 * ((B * k * Real.cos (k * t) : ℝ) : ℂ) * (vint (T 1 2) t + vint (T 2 1) t)
      ∧ ‖rhs31 (waveTT (fun _ => 0) (fun s => ((B * Real.sin (k * s) : ℝ) : ℂ))) T t
          - rhs33 (waveTT (fun _ => 0) (fun s => ((B * Real.sin (k * s) : ℝ) : ℂ))) T t‖
        ≤ 1 / 2 * a * (|B| * k ^ 2) * ((∫ x : Sp, ‖T 1 2 (pt3 x t)‖) + ∫ x : Sp, ‖T 2 1 (pt3 x t)‖) := by
  set b : ℝ → ℂ := fun s => ((B * Real.sin (k * s) : ℝ) : ℂ) with hbdef
  have hb : ContDiff ℝ 2 b :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  refine ⟨?_, eq33.2.2 b T a (|B| * k ^ 2) t hb (fun s => ?_) hT hz⟩
  · have hd : DifferentiableAt ℝ b t := (hb.differentiable (by norm_num)) t
    simp only [rhs33, waveTT0_entry, Fin.sum_univ_four]
    have hdb : deriv b t = ((B * (k * Real.cos (k * t)) : ℝ) : ℂ) := by rw [hbdef, deriv_sinw]
    simp [pdc_const, pdc_tw0 b t hd, hdb]
    ring
  · rw [hbdef, deriv2_sinw, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg k)]
    have h1 := Real.abs_sin_le_one (k * s)
    have h0 : 0 ≤ |B| * k ^ 2 := by positivity
    calc |B| * k ^ 2 * |Real.sin (k * s)| ≤ |B| * k ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 h0
      _ = |B| * k ^ 2 := mul_one _

/-! ## The two types of p. 161 and the count of the pairs in (33) -/

/-- The spatial block of leg 41's `rot45`: the rotation by 45° about the x₁-axis, x₂ = (x₂′ − x₃′)/√2,
x₃ = (x₂′ + x₃′)/√2. -/
noncomputable def q45 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, Real.sqrt 2 / 2, -(Real.sqrt 2 / 2);
     0, Real.sqrt 2 / 2, Real.sqrt 2 / 2]

/-- The system T turned by `rot45`: T′_μν(x, t) = Σ_αβ Λ_μα Λ_νβ T_αβ(Λᵀx, t). -/
noncomputable def turnT (T : Fin 4 → Fin 4 → Pt → ℂ) : Fin 4 → Fin 4 → Pt → ℂ :=
  fun μ ν y => ∑ α, ∑ β, (rot45 μ α : ℂ) * (rot45 ν β : ℂ) * T α β (pt3 (orthE q45ᵀ (sp3 y)) (y 3))

theorem q45_orth : q45ᵀ * q45 = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [q45, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [h2]

theorem vint_comp_orth {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (g : Sp → ℂ) :
    ∫ x : Sp, g (orthE Q x) = ∫ x : Sp, g x :=
  (oE Q hQ).measurePreserving.integral_comp (oE Q hQ).toHomeomorph.measurableEmbedding g

set_option maxHeartbeats 1000000 in
/-- ∫T′ dV = Λ (∫T dV) Λᵀ: turning the system turns the integrals of its components. -/
theorem vint_turnT {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : ∀ ϱ σ, Continuous (T ϱ σ))
    (hz : ∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) (μ ν : Fin 4) (t : ℝ) :
    vint (turnT T μ ν) t = ∑ α, ∑ β, (rot45 μ α : ℂ) * (rot45 ν β : ℂ) * vint (T α β) t := by
  have hI : ∀ α β, Integrable fun x : Sp => T α β (pt3 (orthE q45ᵀ x) t) := fun α β => by
    have h := integrable_slice (hT α β) (hz α β) t
    exact ((oE q45ᵀ (tQ_orth q45_orth)).measurePreserving.integrable_comp_emb
      (oE q45ᵀ (tQ_orth q45_orth)).toHomeomorph.measurableEmbedding).2 h
  simp only [vint, turnT, sp3_pt3, pt3_three]
  rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => (hI α β).const_mul _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => (hI α β).const_mul _]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_const_mul]
  congr 1
  exact vint_comp_orth (tQ_orth q45_orth) fun x => T α β (pt3 x t)

/-- The two types of p. 161 "unterscheiden sich nicht dem Wesen, sondern nur der Orientierung nach": the wave
γ₂₃ = γ₃₂ = b acting on the system turned by 45° about x₁ gives in (33) exactly what the wave γ₂₂ = −γ₃₃ = b gives on
the system itself, with the sum over all ordered pairs; with the entry 2, 3 alone (the pair 2, 3 counted once) it gives
half of it, for every system with T₂₃ = T₃₂. -/
theorem types_rhs33 {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : ∀ ϱ σ, Continuous (T ϱ σ))
    (hz : ∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) (b : ℝ → ℂ) (t : ℝ)
    (hb : DifferentiableAt ℝ b t) :
    rhs33 (waveTT (fun _ => 0) b) (turnT T) t = rhs33 (waveTT b (fun _ => 0)) T t
    ∧ (T 1 2 = T 2 1 → rhs33 (lit23 b) (turnT T) t = 1 / 2 * rhs33 (waveTT b (fun _ => 0)) T t) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hv := vint_turnT hT hz
  refine ⟨?_, fun hs => ?_⟩
  · simp only [rhs33, waveTT0_entry, waveTTp_entry, Fin.sum_univ_four]
    simp [pdc_const, pdc_neg, pdc_tw0 b t hb, hv, rot45, Fin.sum_univ_four]
    linear_combination (1 / 2 * deriv b t * (vint (T 1 1) t - vint (T 2 2) t)) * h2
  · simp only [rhs33, lit23_entry, waveTTp_entry, Fin.sum_univ_four]
    simp [pdc_const, pdc_neg, pdc_tw0 b t hb, hv, rot45, Fin.sum_univ_four, hs]
    linear_combination (1 / 4 * deriv b t * (vint (T 1 1) t - vint (T 2 2) t)) * h2

/-! ## `Eq34` (iii): the sign of the energy current -/

/-- For a real profile f and ϰ > 0 the wave γ₂₃ = γ₃₂ = f(t − x₁) carries energy wherever f′ ≠ 0:
t₄₁/i = f′²/2ϰ > 0. -/
theorem wave_flux_pos (f : ℝ → ℝ) (κ : ℝ) (hκ : 0 < κ) (y : Pt) (hf : DifferentiableAt ℝ f (y 3 - y 0))
    (h0 : deriv f (y 3 - y 0) ≠ 0) :
    t9x (waveTT (fun _ => 0) fun s => (f s : ℂ)) κ 3 0 y / Complex.I
        = ((deriv f (y 3 - y 0) ^ 2 / (2 * κ) : ℝ) : ℂ)
      ∧ 0 < deriv f (y 3 - y 0) ^ 2 / (2 * κ) := by
  have hd : HasDerivAt (fun s => (f s : ℂ)) ((deriv f (y 3 - y 0) : ℝ) : ℂ) (y 3 - y 0) :=
    hf.hasDerivAt.ofReal_comp
  refine ⟨?_, div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))) (by linarith)⟩
  rw [eq34.2.2.1 _ κ y hd.differentiableAt, hd.deriv]; push_cast; ring

/-- With the complex profile b(u) = i sin u the same row of (9) gives t₄₁/i = −1/2ϰ at u = 0: "it transports energy"
holds for a real profile with f′ ≠ 0 and ϰ > 0, not for every b. -/
theorem wave_flux_complex (κ : ℝ) (y : Pt) (hy : y 3 - y 0 = 0) :
    t9x (waveTT (fun _ => 0) fun s => Complex.I * (Real.sin s : ℂ)) κ 3 0 y / Complex.I = -1 / (2 * (κ : ℂ)) := by
  have hd : HasDerivAt (fun s => Complex.I * (Real.sin s : ℂ)) (Complex.I * (Real.cos (y 3 - y 0) : ℂ))
      (y 3 - y 0) := ((Real.hasDerivAt_sin _).ofReal_comp).const_mul Complex.I
  rw [eq34.2.2.1 _ κ y hd.differentiableAt, hd.deriv, hy]
  simp

/-! ## The count of the pairs in (9) and (16) -/

/-- For the array of (16)'s bracket, α₂₂ = −α₃₃ = a, α₂₃ = α₃₂ = c: the sum of the squares over all ordered pairs,
which (9) forms, is 2(((α₂₂ − α₃₃)/2)² + α₂₃²) = 2(a² + c²); over the pairs counted once, α ≤ β, it is 2a² + c². With
t₄₁/i = f′²/4ϰ times the sum, the ordered count gives 1/2ϰ times the bracket for both types; the count once gives
(16)'s 1/4ϰ for the type with α₂₃ alone and 1/2ϰ for the type with α₂₂ = −α₃₃ alone. -/
theorem pairs_count (a c : ℂ) :
    ∑ α, ∑ β, aProper a c α β ^ 2 = 2 * (a ^ 2 + c ^ 2)
      ∧ ∑ α, ∑ β, (if α ≤ β then aProper a c α β ^ 2 else 0) = 2 * a ^ 2 + c ^ 2 := by
  constructor <;> simp [Fin.sum_univ_four, aProper] <;> ring

/-- No count of the pairs once is a fixed multiple of (16)'s bracket ((α₂₂ − α₃₃)/2)² + α₂₃² for every wave: (16)'s
1/4ϰ is not the value of either count for both types. -/
theorem once_not_bracket : ¬∃ k : ℂ, ∀ a c : ℂ,
    ∑ α, ∑ β, (if α ≤ β then aProper a c α β ^ 2 else 0) = k * (a ^ 2 + c ^ 2) := by
  rintro ⟨k, hk⟩
  have h1 := hk 1 0
  have h2 := hk 0 1
  rw [(pairs_count 1 0).2] at h1
  rw [(pairs_count 0 1).2] at h2
  norm_num at h1 h2
  rw [← h2] at h1
  norm_num at h1

/-! ## `Eq31` (iv) is met by a family that is not 0 -/

/-- The field γ₂₃ = γ₃₂ = h(t), the same at every point of space. -/
noncomputable def unif (h : ℝ → ℂ) : Pt → Matrix (Fin 4) (Fin 4) ℂ := fun z => aProper 0 (h (z 3))

/-- The entry 2, 2 of the inverse of −1 + εγ for `unif h`, as a function of t. -/
noncomputable def gu22 (h : ℝ → ℂ) (ε : ℝ) : ℝ → ℂ := fun s => -1 / (1 - ((ε : ℂ) * h s) ^ 2)

/-- The entry 2, 3 of the inverse of −1 + εγ for `unif h`, as a function of t. -/
noncomputable def gu23 (h : ℝ → ℂ) (ε : ℝ) : ℝ → ℂ := fun s => -((ε : ℂ) * h s) / (1 - ((ε : ℂ) * h s) ^ 2)

/-- The inverse of −1 + εγ for `unif h`. -/
noncomputable def gunif (h : ℝ → ℂ) (ε : ℝ) (z : Pt) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1, 0, 0, 0;
     0, gu22 h ε (z 3), gu23 h ε (z 3), 0;
     0, gu23 h ε (z 3), gu22 h ε (z 3), 0;
     0, 0, 0, -1]

/-- φ(x), leg 42's bump, as a complex field. -/
noncomputable def φb : Pt → ℂ := fun z => ((bw (sp3 z) : ℝ) : ℂ)

/-- T₂₃ = T₃₂ = φ(x), every other component 0. -/
noncomputable def Tb : Fin 4 → Fin 4 → Pt → ℂ := fun ϱ σ z => aProper 0 (φb z) ϱ σ

/-- 𝔗₄⁴ = −ε φ(x) g²³, every other 𝔗_μ^σ 0. -/
noncomputable def Tu (h : ℝ → ℂ) (ε : ℝ) : Fin 4 → Fin 4 → Pt → ℂ := fun μ σ =>
  if μ = 3 ∧ σ = 3 then fun z => -(ε : ℂ) * φb z * gu23 h ε (z 3) else fun _ => 0

theorem Tb_entry (ϱ σ : Fin 4) :
    Tb ϱ σ = if (ϱ = 1 ∧ σ = 2) ∨ (ϱ = 2 ∧ σ = 1) then φb else fun _ => 0 := by
  fin_cases ϱ <;> fin_cases σ <;> funext z <;> simp [Tb, aProper]

theorem gunif_inv (h : ℝ → ℂ) (ε : ℝ) (z : Pt) (hn : 1 - ((ε : ℂ) * h (z 3)) ^ 2 ≠ 0) :
    (-1 + (ε : ℂ) • unif h z) * gunif h ε z = 1 := by
  have h' : 1 - (ε : ℂ) ^ 2 * h (z 3) ^ 2 ≠ 0 := by rwa [mul_pow] at hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unif, aProper, gunif, gu22, gu23, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    field_simp <;> ring

theorem contDiff_t {n : ℕ∞} {g : ℝ → ℂ} (hg : ContDiff ℝ n g) : ContDiff ℝ n fun z : Pt => g (z 3) :=
  hg.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).contDiff

theorem gu_contDiff {h : ℝ → ℂ} {B ε : ℝ} (hh : ContDiff ℝ 1 h) (hB : ∀ s, ‖h s‖ ≤ B)
    (hε : |ε| < 1 / (B + 1)) : ContDiff ℝ 1 (gu22 h ε) ∧ ContDiff ℝ 1 (gu23 h ε) := by
  have hw : ContDiff ℝ 1 fun s => (ε : ℂ) * h s := contDiff_const.mul hh
  have hd : ContDiff ℝ 1 fun s => 1 - ((ε : ℂ) * h s) ^ 2 := contDiff_const.sub (hw.pow 2)
  have hne : ∀ s, 1 - ((ε : ℂ) * h s) ^ 2 ≠ 0 := fun s => one_sub_sq_ne (norm_eps_b_lt hB hε s)
  have hi := hd.inv hne
  exact ⟨by unfold gu22; simpa [div_eq_mul_inv] using (contDiff_const (c := (-1 : ℂ))).mul hi,
    by unfold gu23; simpa [div_eq_mul_inv] using hw.neg.mul hi⟩

/-- ∂/∂x_c of a function of t alone. -/
theorem pdc_t (g : ℝ → ℂ) (y : Pt) (hg : DifferentiableAt ℝ g (y 3)) (c : Fin 4) :
    pdc (fun z : Pt => g (z 3)) c y = if c = 3 then deriv g (y 3) else 0 := by
  have h : HasFDerivAt (fun z : Pt => g (z 3))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g (y 3))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)) y :=
    hg.hasDerivAt.hasFDerivAt.comp y (hasFDerivAt_apply 3 y)
  simp only [pdc, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  fin_cases c <;> simp

theorem φb_contDiff : ContDiff ℝ 1 φb := Complex.ofRealCLM.contDiff.comp (bw.contDiff.comp S3.contDiff)

theorem φb_far (x : Sp) (s : ℝ) (hx : 2 < ‖x‖) : φb (pt3 x s) = 0 := by
  have : bw x = 0 := bw.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
  simp [φb, sp3_pt3, this]

/-- ∂φ(x)/∂t = 0. -/
theorem pdc_φb3 (y : Pt) : pdc φb 3 y = 0 := by
  have h2 : HasFDerivAt (fun z : Pt => bw (sp3 z)) ((fderiv ℝ (fun x : Sp => bw x) (sp3 y)).comp S3) y :=
    (diff_bw (sp3 y)).hasFDerivAt.comp y S3.hasFDerivAt
  rw [show φb = fun z => ((bw (sp3 z) : ℝ) : ℂ) from rfl, pdc_ofReal h2.differentiableAt 3, Einstein1915.Nov4.pd,
    h2.fderiv]
  simp [S3_single3]

/-- The matter equation holds at every μ for 𝔗 = εT with T = `Tb`, g^ϱσ = `gunif`, 𝔗_μ^σ = `Tu`: at μ = 4 the two
terms are ±i ε φ ∂g²³/∂t, at μ = 1, 2, 3 both are 0. -/
theorem matEq_Tu {h : ℝ → ℂ} {ε : ℝ} (hG : Differentiable ℝ (gu23 h ε)) (μ : Fin 4) (y : Pt) :
    matEq (Tu h ε) (gunif h ε) (fun ϱ σ z => (ε : ℂ) * Tb ϱ σ z + (ε : ℂ) ^ 2 * 0) μ y = 0 := by
  have hg12 : (fun z => gunif h ε z 1 2) = fun z => gu23 h ε (z 3) := by funext z; simp [gunif]
  have hg21 : (fun z => gunif h ε z 2 1) = fun z => gu23 h ε (z 3) := by funext z; simp [gunif]
  have hp : ∀ c, pdx (fun z => gu23 h ε (z 3)) c y
      = if c = 3 then -Complex.I * deriv (gu23 h ε) (y 3) else 0 := by
    intro c; unfold pdx; rw [pdc_t _ y (hG _), pdc_t _ y (hG _)]; split_ifs <;> simp_all
  have hT : ∀ ϱ σ, Tb ϱ σ y = if (ϱ = 1 ∧ σ = 2) ∨ (ϱ = 2 ∧ σ = 1) then φb y else 0 := by
    intro ϱ σ; fin_cases ϱ <;> fin_cases σ <;> simp [Tb, aProper]
  have h2 : ∑ ϱ, ∑ σ, pdx (fun z => gunif h ε z ϱ σ) μ y * ((ε : ℂ) * Tb ϱ σ y + (ε : ℂ) ^ 2 * 0)
      = 2 * (ε : ℂ) * φb y * pdx (fun z => gu23 h ε (z 3)) μ y := by
    simp only [hT, Fin.sum_univ_four]
    simp [hg12, hg21]; ring
  unfold matEq; rw [h2, hp]
  by_cases hμ : μ = 3
  · subst hμ
    have h1 : ∑ σ, pdx (Tu h ε 3 σ) σ y = pdx (fun z => -(ε : ℂ) * φb z * gu23 h ε (z 3)) 3 y := by
      simp [Fin.sum_univ_four, Tu, pdx_const]
    have hF : DifferentiableAt ℝ (fun z => -(ε : ℂ) * φb z) y :=
      (differentiableAt_const _).mul ((φb_contDiff.differentiable one_ne_zero) y)
    have hG' : DifferentiableAt ℝ (fun z : Pt => gu23 h ε (z 3)) y := (hG _).comp y (differentiableAt_apply 3 y)
    have hm := pdc_mul hF hG' 3
    beta_reduce at hm
    rw [h1, pdx_three, hm, pdc_const_mul _ _ y ((φb_contDiff.differentiable one_ne_zero) y), pdc_φb3,
      pdc_t _ y (hG _)]
    simp; ring
  · have h1 : ∑ σ, pdx (Tu h ε μ σ) σ y = 0 := by simp [Tu, hμ, pdx_const]
    rw [h1]; simp [hμ]

/-- ∫ Σ_ϱσ ∂γ_ϱσ/∂t T_ϱσ dV for `unif h` and `Tb`: h′(t) ∫φ dV. -/
theorem rhs31_unif {h : ℝ → ℂ} (hh : Differentiable ℝ h) (t : ℝ) :
    rhs31 (unif h) Tb t = deriv h t * ((∫ x, bw x : ℝ) : ℂ) := by
  have he : ∀ ϱ σ, (fun z => unif h z ϱ σ)
      = if (ϱ = 1 ∧ σ = 2) ∨ (ϱ = 2 ∧ σ = 1) then fun z : Pt => h (z 3) else fun _ => 0 := by
    intro ϱ σ; fin_cases ϱ <;> fin_cases σ <;> funext z <;> simp [unif, aProper]
  have hi : ∀ y, ∑ ϱ, ∑ σ, pdc (fun z => unif h z ϱ σ) 3 y * Tb ϱ σ y = 2 * deriv h (y 3) * φb y := by
    intro y
    simp only [he, Tb_entry, Fin.sum_univ_four]
    simp [pdc_const, pdc_t _ y (hh _)]; ring
  have hv : ∀ x : Sp, φb (pt3 x t) = ((bw x : ℝ) : ℂ) := fun x => by simp [φb, sp3_pt3]
  simp only [rhs31, vint, hi, pt3_three, hv, integral_const_mul, integral_complex_ofReal]
  ring

/-- `Eq31` (iv) is not vacuous: for γ₂₃ = γ₃₂ = h(t) with h C¹ and |h| ≤ B, T₂₃ = T₃₂ = φ(x), S = 0 and the inverse
`gunif`, the family `Tu` meets every hypothesis of (iv) for 0 < |ε| < 1/(B + 1), and (dE/dt)/ε² → h′(t) ∫φ dV, which
is not 0 where h′(t) ≠ 0 (∫φ > 0). -/
theorem eq31_iv_witness {h : ℝ → ℂ} {B : ℝ} (hh : ContDiff ℝ 1 h) (hB : ∀ s, ‖h s‖ ≤ B) (t : ℝ) :
    (∀ ε : ℝ, ε ≠ 0 → |ε| < 1 / (B + 1) → (∀ μ σ, ContDiff ℝ 1 (Tu h ε μ σ))
      ∧ (∀ μ σ (x : Sp) (s : ℝ), 2 < ‖x‖ → Tu h ε μ σ (pt3 x s) = 0)
      ∧ ∀ μ y, matEq (Tu h ε) (gunif h ε) (fun ϱ σ z => (ε : ℂ) * Tb ϱ σ z + (ε : ℂ) ^ 2 * 0) μ y = 0)
    ∧ Tendsto (fun ε : ℝ => deriv (vint (Tu h ε 3 3)) t / (ε : ℂ) ^ 2) (𝓝[≠] 0)
        (𝓝 (deriv h t * ((∫ x, bw x : ℝ) : ℂ)))
    ∧ 0 < ∫ x, bw x := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hTm : ∀ ε : ℝ, ε ≠ 0 → |ε| < 1 / (B + 1) → (∀ μ σ, ContDiff ℝ 1 (Tu h ε μ σ))
      ∧ (∀ μ σ (x : Sp) (s : ℝ), 2 < ‖x‖ → Tu h ε μ σ (pt3 x s) = 0)
      ∧ ∀ μ y, matEq (Tu h ε) (gunif h ε) (fun ϱ σ z => (ε : ℂ) * Tb ϱ σ z + (ε : ℂ) ^ 2 * 0) μ y = 0 := by
    intro ε _ hε
    have hG := (gu_contDiff hh hB hε).2
    refine ⟨fun μ σ => ?_, fun μ σ x s hx => ?_, matEq_Tu (hG.differentiable one_ne_zero)⟩
    · unfold Tu; split_ifs
      · exact (contDiff_const.mul φb_contDiff).mul (contDiff_t hG)
      · exact contDiff_const
    · unfold Tu; split_ifs <;> simp [φb_far x s hx]
  have hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => unif h z ϱ σ := fun ϱ σ => by
    fin_cases ϱ <;> fin_cases σ <;> simp [unif, aProper] <;> first | exact contDiff_const | exact contDiff_t hh
  have hT : ∀ ϱ σ, Continuous (Tb ϱ σ) := fun ϱ σ => by
    rw [Tb_entry]; split_ifs
    · exact φb_contDiff.continuous
    · exact continuous_const
  have hz : ∀ ϱ σ (x : Sp) (s : ℝ), 2 < ‖x‖ → Tb ϱ σ (pt3 x s) = 0 ∧ (fun _ _ _ => (0 : ℂ)) ϱ σ (pt3 x s) = 0 :=
    fun ϱ σ x s hx => ⟨by rw [Tb_entry]; split_ifs <;> simp [φb_far x s hx], rfl⟩
  have hg : ∀ ε : ℝ, ε ≠ 0 → |ε| < 1 / (B + 1) →
      (∀ ϱ σ, ContDiff ℝ 1 fun z => gunif h ε z ϱ σ) ∧ ∀ y, (-1 + (ε : ℂ) • unif h y) * gunif h ε y = 1 := by
    intro ε _ hε
    obtain ⟨h22, h23⟩ := gu_contDiff hh hB hε
    refine ⟨fun ϱ σ => ?_, fun y => gunif_inv h ε y (one_sub_sq_ne (norm_eps_b_lt hB hε _))⟩
    fin_cases ϱ <;> fin_cases σ <;> simp [gunif] <;>
      first | exact contDiff_const | exact contDiff_t h22 | exact contDiff_t h23
  have hlim := (eq31.2.2 (unif h) Tb (fun _ _ _ => 0) (gunif h) 2 (1 / (B + 1)) (by positivity) hγ hT
    (fun _ _ => continuous_const) hz hg t).2 (Tu h) hTm
  rw [rhs31_unif (hh.differentiable one_ne_zero)] at hlim
  exact ⟨hTm, hlim, bw.integral_pos⟩

/-! ## `Eq33` (iii) for a system symmetric under x ↦ −x -/

theorem orthE_neg_one (x : Sp) : orthE (-1) x = -x := by
  ext i; simp [orthE, Matrix.neg_mulVec]

theorem neg_one_orth : (-1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (-1) = 1 := by simp

/-- ∫ f dV = 0 for f odd under x ↦ −x (x ↦ −x is orthogonal). -/
theorem integral_odd {f : Sp → ℂ} (hf : ∀ x, f (-x) = -f x) : ∫ x : Sp, f x = 0 := by
  have h := vint_comp_orth neg_one_orth f
  simp only [orthE_neg_one, hf, integral_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- For b(s) = B sin ks and a system with T₂₃ + T₃₂ even under x ↦ −x at the time t (a hypothesis beyond the print):
b′(t − x₁) − b′(t) = Bk [cos kt (cos kx₁ − 1) + sin kt sin kx₁], the odd part integrates to 0, and
|(31) − (33)| ≤ |B| |k|³ a² |cos kt| / 4 · (∫|T₂₃| dV + ∫|T₃₂| dV): one order in ka beyond `eq33_sine`. -/
theorem eq33_even_sine (B k : ℝ) (T : Fin 4 → Fin 4 → Pt → ℂ) (a t : ℝ) (hT : ∀ ϱ σ, Continuous (T ϱ σ))
    (hz : ∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0)
    (he : ∀ x : Sp, T 1 2 (pt3 (-x) t) + T 2 1 (pt3 (-x) t) = T 1 2 (pt3 x t) + T 2 1 (pt3 x t)) :
    ‖rhs31 (waveTT (fun _ => 0) (fun s => ((B * Real.sin (k * s) : ℝ) : ℂ))) T t
        - rhs33 (waveTT (fun _ => 0) (fun s => ((B * Real.sin (k * s) : ℝ) : ℂ))) T t‖
      ≤ |B| * |k| ^ 3 * a ^ 2 * |Real.cos (k * t)| / 4
        * ((∫ x : Sp, ‖T 1 2 (pt3 x t)‖) + ∫ x : Sp, ‖T 2 1 (pt3 x t)‖) := by
  set b : ℝ → ℂ := fun s => ((B * Real.sin (k * s) : ℝ) : ℂ) with hbdef
  have hb : ContDiff ℝ 1 b :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hbd : ∀ s, DifferentiableAt ℝ b s := fun s => (hb.differentiable one_ne_zero) s
  have hd : ∀ s, deriv b s = ((B * (k * Real.cos (k * s)) : ℝ) : ℂ) := fun s => by rw [hbdef, deriv_sinw]
  have hγ : ∀ ϱ σ, ContDiff ℝ 1 fun z => waveTT (fun _ => 0) b z ϱ σ := fun ϱ σ => by
    rw [waveTT0_entry]; split_ifs
    · exact contDiff_tw hb
    · exact contDiff_const
  set S : Pt → ℂ := fun y => T 1 2 y + T 2 1 y with hS
  have hSc : Continuous S := (hT 1 2).add (hT 2 1)
  have hSz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → S (pt3 x s) = 0 := fun x s hx => by
    simp [hS, hz 1 2 x s hx, hz 2 1 x s hx]
  have hI : ∀ w : Sp → ℂ, Continuous w → Integrable fun x : Sp => w x * S (pt3 x t) := fun w hw =>
    (hw.mul (continuous_slice hSc t)).integrable_of_hasCompactSupport (hasCompactSupport_slice hSz t).mul_left
  have hx0 : Continuous fun x : Sp => x 0 := by fun_prop
  have hp : ∀ y : Pt, pdc (fun z : Pt => b (z 3 - z 0)) 3 y = deriv b (y 3 - y 0) := fun y => pdc_tw b y (hbd _)
  have hi : ∀ x : Sp, ∑ ϱ, ∑ σ, (pdc (fun z => waveTT (fun _ => 0) b z ϱ σ) 3 (pt3 x t)
      - pdc (fun z => waveTT (fun _ => 0) b z ϱ σ) 3 (pt3 0 t)) * T ϱ σ (pt3 x t)
      = ((B * k * Real.cos (k * t) * (Real.cos (k * x 0) - 1) : ℝ) : ℂ) * S (pt3 x t)
        + ((B * k * Real.sin (k * t) * Real.sin (k * x 0) : ℝ) : ℂ) * S (pt3 x t) := by
    intro x
    simp only [waveTT0_entry, Fin.sum_univ_four]
    simp [pdc_const, hp, hd, hS, pt3_zero, pt3_three]
    simp only [mul_sub, Complex.cos_sub]; ring
  have hwA : Continuous fun x : Sp => ((B * k * Real.cos (k * t) * (Real.cos (k * x 0) - 1) : ℝ) : ℂ) := by
    fun_prop
  have hwC : Continuous fun x : Sp => ((B * k * Real.sin (k * t) * Real.sin (k * x 0) : ℝ) : ℂ) := by
    fun_prop
  have h0 : ∫ x : Sp, ((B * k * Real.sin (k * t) * Real.sin (k * x 0) : ℝ) : ℂ) * S (pt3 x t) = 0 := by
    refine integral_odd fun x => ?_
    have hn : (-x) 0 = -x 0 := rfl
    have hSe : S (pt3 (-x) t) = S (pt3 x t) := he x
    rw [hn, hSe, mul_neg, Real.sin_neg]; push_cast; ring
  rw [rhs31_sub_rhs33 hγ hT hz t]
  simp only [hi]
  rw [integral_add (hI _ hwA) (hI _ hwC), h0, add_zero, norm_mul]
  set C : ℝ := |B| * |k| ^ 3 * a ^ 2 * |Real.cos (k * t)| / 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ x : Sp, ‖((B * k * Real.cos (k * t) * (Real.cos (k * x 0) - 1) : ℝ) : ℂ) * S (pt3 x t)‖
      ≤ C * (‖T 1 2 (pt3 x t)‖ + ‖T 2 1 (pt3 x t)‖) := fun x => by
    by_cases hx : ‖x‖ ≤ a
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have hS1 : ‖S (pt3 x t)‖ ≤ ‖T 1 2 (pt3 x t)‖ + ‖T 2 1 (pt3 x t)‖ := norm_add_le _ _
      have hc : |Real.cos (k * x 0) - 1| ≤ (k * x 0) ^ 2 / 2 := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one (k * x 0)])]
        linarith [Real.one_sub_sq_div_two_le_cos (x := k * x 0)]
      have hx1 : |x 0| ≤ a := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hx
      have hka : (k * x 0) ^ 2 ≤ |k| ^ 2 * a ^ 2 := by
        rw [mul_pow, ← sq_abs (x 0), ← sq_abs k]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx1 2) (by positivity)
      calc |B| * |k| * |Real.cos (k * t)| * |Real.cos (k * x 0) - 1| * ‖S (pt3 x t)‖
          ≤ |B| * |k| * |Real.cos (k * t)| * (|k| ^ 2 * a ^ 2 / 2)
              * (‖T 1 2 (pt3 x t)‖ + ‖T 2 1 (pt3 x t)‖) := by
            gcongr
            exact hc.trans (by linarith)
        _ = C * (‖T 1 2 (pt3 x t)‖ + ‖T 2 1 (pt3 x t)‖) := by rw [hC]; ring
    · simp [hSz x t (lt_of_not_ge hx)]
      positivity
  have hint : Integrable fun x : Sp => C * (‖T 1 2 (pt3 x t)‖ + ‖T 2 1 (pt3 x t)‖) :=
    (((integrable_slice (hT 1 2) (hz 1 2) t).norm).add ((integrable_slice (hT 2 1) (hz 2 1) t).norm)).const_mul C
  have hle := norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
  rw [integral_const_mul, integral_add (integrable_slice (hT 1 2) (hz 1 2) t).norm
    (integrable_slice (hT 2 1) (hz 2 1) t).norm] at hle
  calc ‖(1 / 2 : ℂ)‖ * ‖∫ x : Sp, ((B * k * Real.cos (k * t) * (Real.cos (k * x 0) - 1) : ℝ) : ℂ) * S (pt3 x t)‖
      ≤ 1 / 2 * (C * ((∫ x : Sp, ‖T 1 2 (pt3 x t)‖) + ∫ x : Sp, ‖T 2 1 (pt3 x t)‖)) := by
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]; gcongr
    _ = _ := by rw [hC]; ring

end Einstein1918.Gravitationswellen
