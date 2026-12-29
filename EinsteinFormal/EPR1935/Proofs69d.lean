import EinsteinFormal.EPR1935.Statements69d
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Proofs for Einstein, Podolsky & Rosen (1935): the wave functions of the paper, leg 69d

* `eqPlaneWave1935`
* `eqEPRExample1935`
-/

set_option autoImplicit false

namespace Einstein1935.EPR

open MeasureTheory Complex SchwartzMap FourierTransform

private lemma pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

/-- `(h/2πi) d/dx e^{(2πi/h) k x + c} = k e^{(2πi/h) k x + c}`. -/
private lemma momentum_exp {h : ℝ} (hh : h ≠ 0) (k : ℝ) (c : ℂ) (x : ℝ) :
    momentumOp h (fun x : ℝ => exp (2 * Real.pi * I / h * k * x + c)) x = k * exp (2 * Real.pi * I / h * k * x + c) := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * I / h * k * (x : ℂ) + c) (2 * Real.pi * I / h * k) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * I / h * k)).add_const c
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hp := pi_ne
  rw [momentumOp, h1.cexp.deriv]
  field_simp

private lemma momentum_plane {h : ℝ} (hh : h ≠ 0) (p x : ℝ) : momentumOp h (planeWave h p) x = p * planeWave h p x := by
  have h1 := momentum_exp hh p 0 x
  simp only [add_zero] at h1
  exact h1

private lemma momentum_psi {h : ℝ} (hh : h ≠ 0) (x₀ p x : ℝ) : momentumOp h (eprPsi h x₀ p) x = -p * eprPsi h x₀ p x := by
  have h1 := momentum_exp hh (-p) (2 * Real.pi * I / h * x₀ * p) x
  have e : (fun x : ℝ => exp (2 * Real.pi * I / h * ((-p : ℝ) : ℂ) * x + 2 * Real.pi * I / h * x₀ * p)) = eprPsi h x₀ p := by
    funext y; unfold eprPsi; congr 1; push_cast; ring
  rw [e] at h1
  rw [h1, show exp (2 * Real.pi * I / h * ((-p : ℝ) : ℂ) * x + 2 * Real.pi * I / h * x₀ * p) = eprPsi h x₀ p x from congrFun e x]
  push_cast; ring

private lemma norm_phase (t : ℝ) : ‖exp (2 * Real.pi * I * t)‖ = 1 := by
  rw [show 2 * Real.pi * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma commutator (h : ℝ) (ψ : ℝ → ℂ) (x : ℝ) (hψ : DifferentiableAt ℝ ψ x) :
    momentumOp h (positionOp ψ) x - positionOp (momentumOp h ψ) x = h / (2 * Real.pi * I) * ψ x := by
  have h1 : HasDerivAt (positionOp ψ) (1 * ψ x + x * deriv ψ x) x := (Complex.ofRealCLM.hasDerivAt (x := x)).mul hψ.hasDerivAt
  simp only [momentumOp, h1.deriv, positionOp]
  ring

theorem eqPlaneWave1935 : EqPlaneWave1935 := by
  intro h hh
  refine ⟨momentum_plane hh.ne', fun p₀ a heq => ?_, fun p₀ a b => ?_, fun ψ hψ a b h1 h2 x => ?_⟩
  · have hv : ∀ x : ℝ, (x : ℂ) = a := fun x => mul_right_cancel₀ (exp_ne_zero _) (congrFun heq x)
    have := (hv 0).trans (hv 1).symm
    norm_num at this
  · have e : ∀ x : ℝ, (starRingEnd ℂ) (planeWave h p₀ x) * planeWave h p₀ x = 1 := by
      intro x
      have hn : ‖planeWave h p₀ x‖ = 1 := by
        have := norm_phase (p₀ * x / h)
        rw [planeWave, ← this]; congr 2; push_cast; ring
      rw [Complex.conj_mul', hn]; norm_num
    simp only [e, intervalIntegral.integral_const]
    simp
  · have hc := commutator h ψ x (hψ x)
    have hq : positionOp ψ = fun x => b * ψ x := funext h2
    have hm : momentumOp h (positionOp ψ) x = b * momentumOp h ψ x := by
      rw [hq]; simp only [momentumOp, deriv_const_mul_field]; ring
    rw [hm, positionOp, h1] at hc
    have h3 := h2 x
    rw [positionOp] at h3
    have h4 : (h / (2 * Real.pi * I) : ℂ) * ψ x = 0 := by rw [← hc]; linear_combination -a * h3
    exact (mul_eq_zero.1 h4).resolve_left (div_ne_zero (by exact_mod_cast hh.ne') pi_ne)

/-! ## The two particles -/

private lemma inner_g {h : ℝ} (hh : h ≠ 0) (x₀ x p : ℝ) (g : 𝓢(ℝ, ℂ)) :
    ∫ x₂ : ℝ, eprKernel h x₀ p x x₂ * g x₂ = exp (2 * Real.pi * I * ((p / h * (x + x₀) : ℝ) : ℂ)) * 𝓕 g (p / h) := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [eprKernel, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

private lemma int_g {h : ℝ} (hh : h ≠ 0) (g : 𝓢(ℝ, ℂ)) : Integrable fun p : ℝ => 𝓕 g (p / h) :=
  (𝓕 g).integrable.comp_div hh

private lemma phi_int {h : ℝ} (hh : h ≠ 0) (x₀ x : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Integrable fun p : ℝ => ∫ x₂ : ℝ, eprKernel h x₀ p x x₂ * g x₂ := by
  simp only [inner_g hh]
  refine (int_g hh g).bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun p => (norm_phase _).le)

private lemma phi_eq {h : ℝ} (hh : 0 < h) (x₀ x : ℝ) (g : 𝓢(ℝ, ℂ)) : eprPhi h x₀ x g = h * g (x + x₀) := by
  have hinv : 𝓕⁻ (𝓕 g) (x + x₀) = g (x + x₀) := by rw [FourierTransform.fourierInv_fourier_eq]
  have key : ∀ q : ℝ, exp (((2 * Real.pi * inner ℝ q (x + x₀) : ℝ) : ℂ) * I) • 𝓕 g q
      = exp (2 * Real.pi * I * ((q * (x + x₀) : ℝ) : ℂ)) * 𝓕 g q := by
    intro q
    have e : (((2 * Real.pi * inner ℝ q (x + x₀) : ℝ) : ℂ) * I) = 2 * Real.pi * I * ((q * (x + x₀) : ℝ) : ℂ) := by
      rw [show (inner ℝ q (x + x₀) : ℝ) = q * (x + x₀) by simp [mul_comm]]
      push_cast; ring
    rw [e, smul_eq_mul]
  rw [← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [key, eprPhi, inner_g hh.ne']
  have h1 := Measure.integral_comp_div (fun q : ℝ => exp (2 * Real.pi * I * ((q * (x + x₀) : ℝ) : ℂ)) * 𝓕 g q) h
  rw [abs_of_pos hh, Complex.real_smul] at h1
  exact h1

private lemma kernel_split (h x₀ p x₁ x₂ : ℝ) : eprKernel h x₀ p x₁ x₂ = eprPsi h x₀ p x₂ * planeWave h p x₁ := by
  unfold eprKernel eprPsi planeWave
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma state_inner {h : ℝ} (hh : h ≠ 0) (x₀ p x₁ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ∫ x₂ : ℝ, eprKernel h x₀ p x₁ x₂ * (f x₁ * g x₂)
      = exp (2 * Real.pi * I * ((p / h * (x₁ + x₀) : ℝ) : ℂ)) * (f x₁ * 𝓕 g (p / h)) := by
  have e : ∀ x₂ : ℝ, eprKernel h x₀ p x₁ x₂ * (f x₁ * g x₂) = f x₁ * (eprKernel h x₀ p x₁ x₂ * g x₂) := fun x₂ => by ring
  simp only [e, integral_const_mul, inner_g hh]
  ring

private lemma joint {h : ℝ} (hh : h ≠ 0) (x₀ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    Integrable (Function.uncurry fun p x₁ : ℝ => exp (2 * Real.pi * I * ((p / h * (x₁ + x₀) : ℝ) : ℂ)) * (f x₁ * 𝓕 g (p / h)))
      (volume.prod volume) := by
  have h1 : Integrable (fun z : ℝ × ℝ => 𝓕 g (z.1 / h) * f z.2) (volume.prod volume) := (int_g hh g).mul_prod f.integrable
  have h2 := h1.bdd_mul (c := 1) (f := fun z : ℝ × ℝ => exp (2 * Real.pi * I * ((z.1 / h * (z.2 + x₀) : ℝ) : ℂ)))
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun z => (norm_phase _).le)
  refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry]
  ring

theorem eqEPRExample1935 : EqEPRExample1935 := by
  intro h x₀ hh
  have h0 := hh.ne'
  refine ⟨⟨kernel_split h x₀, fun f g => ⟨?_, ?_⟩⟩, fun p x => ⟨momentum_plane h0 p x, momentum_psi h0 x₀ p x⟩,
    fun x g => ⟨phi_int h0 x₀ x g, phi_eq hh x₀ x g⟩, fun f g => ?_, fun x g => ?_, fun ψ x hψ => commutator h ψ x hψ⟩
  · simp only [state_inner h0]
    exact (joint h0 x₀ f g).integral_prod_left
  · unfold eprState
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ => ?_)
    simp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₂ => ?_)
    simp only [kernel_split]
    ring
  · unfold eprState
    simp only [state_inner h0]
    rw [integral_integral_swap (joint h0 x₀ f g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ => ?_)
    simp only [eprPhi, inner_g h0]
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only
    ring
  · let k : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (y : ℂ)) g
    have hk : (k : ℝ → ℂ) = positionOp g := by
      funext y
      exact SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal g y
    rw [← hk, phi_eq hh, phi_eq hh, hk, positionOp]
    push_cast
    ring

end Einstein1935.EPR
