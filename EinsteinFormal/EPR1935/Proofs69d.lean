import EinsteinFormal.EPR1935.Statements69d
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Proofs for Einstein, Podolsky & Rosen (1935): the wave functions of the paper, leg 69d

* `eqPlaneWave1935`
* `eqNoCommonEigenfunction1935`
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
  refine ⟨momentum_plane hh.ne', fun p₀ a heq => ?_, fun p₀ a b => ?_⟩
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

/-! ## Momentum and coordinate on tempered distributions -/

private lemma xg_apply (g : 𝓢(ℝ, ℂ)) (y : ℝ) : SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (y : ℂ)) g y = y * g y :=
  SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal g y

private lemma deriv_xg (g : 𝓢(ℝ, ℂ)) :
    SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (y : ℂ)) g)
      = g + SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (y : ℂ)) (SchwartzMap.derivCLM ℂ ℂ g) := by
  ext y
  have hf : ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (y : ℂ)) g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun y : ℝ => (y : ℂ) * g y := funext (xg_apply g)
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) * g y) (1 * g y + y * deriv g y) y :=
    (Complex.ofRealCLM.hasDerivAt (x := y)).mul (g.hasDerivAt y)
  rw [SchwartzMap.derivCLM_apply, hf, h1.deriv, _root_.add_apply, xg_apply, SchwartzMap.derivCLM_apply, one_mul]

private lemma momentumDist_apply (h : ℝ) (T : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) :
    momentumDist h T g = (h / (2 * Real.pi * I) : ℂ) * T (-SchwartzMap.derivCLM ℂ ℂ g) := rfl

private lemma positionDist_apply (T : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) :
    positionDist T g = T (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (y : ℂ)) g) := rfl

private lemma commutator_dist (h : ℝ) (T : 𝓢'(ℝ, ℂ)) :
    momentumDist h (positionDist T) - positionDist (momentumDist h T) = (h / (2 * Real.pi * I) : ℂ) • T := by
  ext g
  change momentumDist h (positionDist T) g - positionDist (momentumDist h T) g = (h / (2 * Real.pi * I) : ℂ) * T g
  rw [momentumDist_apply, positionDist_apply, positionDist_apply, momentumDist_apply, deriv_xg]
  simp only [map_neg, map_add]
  ring

private lemma delta_ne (x : ℝ) : (TemperedDistribution.delta x : 𝓢'(ℝ, ℂ)) ≠ 0 := by
  obtain ⟨f, hf1, hf2, hf3⟩ : ∃ f : ℝ → ℂ, HasCompactSupport f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ f x = 1 := by
    let b : ContDiffBump x := ⟨1, 2, one_pos, one_lt_two⟩
    refine ⟨fun y => ((b y : ℝ) : ℂ), ?_, Complex.ofRealCLM.contDiff.comp b.contDiff, ?_⟩
    · exact b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
    · simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  intro h0
  have h1 : TemperedDistribution.delta x (hf1.toSchwartzMap hf2) = 0 := by rw [h0]; rfl
  rw [TemperedDistribution.delta_apply] at h1
  have h2 : (hf1.toSchwartzMap hf2) x = f x := rfl
  rw [h2, hf3] at h1
  exact one_ne_zero h1

theorem eqNoCommonEigenfunction1935 : EqNoCommonEigenfunction1935 := by
  intro h hh
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  refine ⟨commutator_dist h, fun p₀ => ⟨𝓕 (TemperedDistribution.delta (-(p₀ / h))), ?_, ?_, ?_⟩, fun x => ⟨delta_ne x, ?_⟩,
    fun T a b ha hb => ?_⟩
  · intro h0
    apply delta_ne (-(p₀ / h))
    have h1 := congrArg (fun T : 𝓢'(ℝ, ℂ) => 𝓕⁻ T) h0
    simp only [FourierTransform.fourierInv_fourier_eq] at h1
    rw [h1]
    ext g
    rw [TemperedDistribution.fourierInv_apply]; rfl
  · intro g
    rw [TemperedDistribution.fourier_apply, TemperedDistribution.delta_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, planeWave]
    congr 2
    push_cast
    field_simp
  · ext g
    change momentumDist h (𝓕 (TemperedDistribution.delta (-(p₀ / h)))) g = (p₀ : ℂ) * (𝓕 (TemperedDistribution.delta (-(p₀ / h)))) g
    rw [momentumDist_apply]
    simp only [TemperedDistribution.fourier_apply, TemperedDistribution.delta_apply, map_neg]
    have h1 : 𝓕 (SchwartzMap.derivCLM ℂ ℂ g) (-(p₀ / h)) = (2 * Real.pi * I * ((-(p₀ / h) : ℝ) : ℂ)) • 𝓕 g (-(p₀ / h)) := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
        show ((SchwartzMap.derivCLM ℂ ℂ g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv g from funext (SchwartzMap.derivCLM_apply ℂ g)]
      exact congrFun (Real.fourier_deriv g.integrable g.differentiable
        (by simpa [funext (SchwartzMap.derivCLM_apply ℂ g)] using (SchwartzMap.derivCLM ℂ ℂ g).integrable)) _
    have hp := pi_ne
    rw [h1, smul_eq_mul]
    push_cast
    field_simp
  · ext g
    change positionDist (TemperedDistribution.delta x) g = (x : ℂ) * TemperedDistribution.delta x g
    rw [positionDist_apply, TemperedDistribution.delta_apply, TemperedDistribution.delta_apply, xg_apply]
  · have h1 := commutator_dist h T
    rw [hb, ha, map_smul, map_smul, ha, hb, smul_comm, sub_self] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (div_ne_zero hc pi_ne)

end Einstein1935.EPR
