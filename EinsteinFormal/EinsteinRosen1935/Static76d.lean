import EinsteinFormal.EinsteinRosen1935.Statements76d
import EinsteinFormal.EinsteinRosen1935.Defs76e
import EinsteinFormal.EinsteinRosen1935.Cleared76c
import Mathlib.Topology.Instances.Matrix

/-!
# Static spherically symmetric fields: lemmas for leg 76d

The left sides of (9) are `g²` times those of (6) and of the gravitational equations where `g ≠ 0`, and vanish at a point where `g = 0` if the equations hold
at the points around it with `g ≠ 0`. The curvature and the electric field of `ds² = −A dx₁² − B (dθ² + sin²θ dφ²) + C dt²`, `φ₄ = P(x₁)`.
-/

set_option autoImplicit false

namespace Einstein1935.EinsteinRosen

open Matrix Finset Filter Topology
open EinsteinFormal.Core

/-! ## 1. The equations (9) where `g ≠ 0`, and where `g = 0` -/

lemma invMetric_adj {n : ℕ} (g : MetricField n) (x : Point n) (i k : Fin n) :
    invMetric g x i k = ((g x).det)⁻¹ * (g x).adjugate i k := by
  simp only [invMetric, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

lemma maxwell_eq {n : ℕ} (g : MetricField n) (φ : Point n → Fin n → ℝ) {x : Point n} (hd : (g x).det ≠ 0) (μ : Fin n) :
    maxwellStar g φ x μ = (g x).det ^ 2 * maxwellDiv g φ x μ := by
  unfold maxwellStar maxwellDiv covDerivTensor2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∀ (a : Fin n) (f : Fin n → ℝ), ∑ τ, christoffel2 g σ a τ x * f τ = ((g x).det)⁻¹ * ∑ τ, chrStar g σ a τ x * f τ := by
    intro a f
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [chr2_eq]; ring
  rw [h1 μ (fun τ => fieldTensor φ x τ ν), h1 ν (fun τ => fieldTensor φ x μ τ), invMetric_adj]
  field_simp

lemma fieldProd_adj {n : ℕ} (g : MetricField n) (F : Matrix (Fin n) (Fin n) ℝ) (x : Point n) (i k : Fin n) :
    fieldProd (invMetric g x) F i k = ((g x).det)⁻¹ * fieldProd (g x).adjugate F i k := by
  simp only [fieldProd, Finset.mul_sum, invMetric_adj]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma fieldSq_adj {n : ℕ} (g : MetricField n) (F : Matrix (Fin n) (Fin n) ℝ) (x : Point n) :
    fieldSq (invMetric g x) F = ((g x).det ^ 2)⁻¹ * fieldSq (g x).adjugate F := by
  simp only [fieldSq, Finset.mul_sum, invMetric_adj]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [← inv_pow]; ring

lemma fieldStarSign_one {n : ℕ} (g : MetricField n) (φ : Point n → Fin n → ℝ) (x : Point n) (i k : Fin n) :
    fieldStarSign 1 g φ x i k = fieldStar g φ x i k := by
  rw [fieldStarSign, fieldStar]; ring

lemma fieldSign_eq {n : ℕ} (κ : ℝ) {g : MetricField n} (φ : Point n → Fin n → ℝ) {x : Point n} (hg : MetricC2At g x) (hd : (g x).det ≠ 0)
    (i k : Fin n) : fieldStarSign κ g φ x i k = (g x).det ^ 2 * (ricci g x i k - κ * emTensor g φ x i k) := by
  rw [fieldStarSign, star_eq hg hd, emTensor, fieldProd_adj, fieldSq_adj]
  field_simp
  ring

lemma field_eq {n : ℕ} {g : MetricField n} (φ : Point n → Fin n → ℝ) {x : Point n} (hg : MetricC2At g x) (hd : (g x).det ≠ 0)
    (i k : Fin n) : fieldStar g φ x i k = (g x).det ^ 2 * (ricci g x i k + fieldProd (invMetric g x) (fieldTensor φ x) i k
      - 1 / 4 * g x i k * fieldSq (invMetric g x) (fieldTensor φ x)) := by
  rw [← fieldStarSign_one, fieldSign_eq 1 φ hg hd, emTensor]
  ring

/-- The potentials are twice continuously differentiable at `x`. -/
def PotentialC2At {n : ℕ} (φ : Point n → Fin n → ℝ) (x : Point n) : Prop :=
  ∀ μ : Fin n, ContDiffAt ℝ 2 (fun z => φ z μ) x

lemma c1_field {n : ℕ} {φ : Point n → Fin n → ℝ} {x : Point n} (hφ : PotentialC2At φ x) (μ ν : Fin n) :
    ContDiffAt ℝ 1 (fun z => fieldTensor φ z μ ν) x := by
  have h := (diff_pderiv (hφ μ) ν).sub (diff_pderiv (hφ ν) μ)
  exact h

lemma cont_pderiv {n : ℕ} {f : Point n → ℝ} {x : Point n} (hf : ContDiffAt ℝ 1 f x) (c : Fin n) : ContinuousAt (pderiv f c) x := by
  have h : ContDiffAt ℝ 0 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact (h.clm_apply contDiffAt_const).continuousAt

lemma cont_star {n : ℕ} (κ : ℝ) {g : MetricField n} {φ : Point n → Fin n → ℝ} {x : Point n} (hg : MetricC2At g x) (hφ : PotentialC2At φ x) :
    (∀ μ, ContinuousAt (fun z => maxwellStar g φ z μ) x) ∧ ∀ i k, ContinuousAt (fun z => fieldStarSign κ g φ z i k) x := by
  have hF : ∀ μ ν, ContinuousAt (fun z => fieldTensor φ z μ ν) x := fun μ ν => (c1_field hφ μ ν).continuousAt
  have hdF : ∀ μ ν c, ContinuousAt (pderiv (fun y => fieldTensor φ y μ ν) c) x := fun μ ν c => cont_pderiv (c1_field hφ μ ν) c
  have hgc : ContinuousAt g x := continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => (hg i k).continuousAt
  have hdet : ContinuousAt (fun z => (g z).det) x := (diff_det hg).continuousAt
  have hadj : ∀ i k, ContinuousAt (fun z => (g z).adjugate i k) x := fun i k =>
    ((continuous_id.matrix_adjugate.matrix_elem i k).continuousAt (x := g x)).comp hgc
  have hchr : ∀ a b c, ContinuousAt (chrStar g a b c) x := fun a b c => (diff_chrStar hg a b c).continuousAt
  have hric : ∀ i k, ContinuousAt (fun z => ricciStar g z i k) x := fun i k => cont_ricciStar hg i k
  have hge : ∀ i k, ContinuousAt (fun z => g z i k) x := fun i k => (hg i k).continuousAt
  constructor
  · intro μ
    unfold maxwellStar
    refine tendsto_finsetSum _ fun ν _ => tendsto_finsetSum _ fun σ _ => ?_
    refine Tendsto.mul (Tendsto.sub (Tendsto.sub (hdet.mul (hdF μ ν σ)) ?_) ?_) (hadj ν σ)
    · exact tendsto_finsetSum _ fun τ _ => (hchr σ μ τ).mul (hF τ ν)
    · exact tendsto_finsetSum _ fun τ _ => (hchr σ ν τ).mul (hF μ τ)
  · intro i k
    unfold fieldStarSign fieldProd fieldSq
    refine Tendsto.add (hric i k) (Tendsto.mul tendsto_const_nhds
      (Tendsto.sub (hdet.mul ?_) (Tendsto.mul (Tendsto.mul tendsto_const_nhds (hge i k)) ?_)))
    · exact tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => ((hF i α).mul (hF k β)).mul (hadj α β)
    · exact tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => tendsto_finsetSum _ fun γ _ => tendsto_finsetSum _ fun δ _ =>
        (((hF α β).mul (hF γ δ)).mul (hadj α γ)).mul (hadj β δ)

/-- If (6) and `R_ik = κ T_ik` hold near `x` where `g ≠ 0`, and there are such points in every neighbourhood of `x`, then the equations without
denominators hold at `x`. -/
lemma star_zero_em {n : ℕ} (κ : ℝ) {g : MetricField n} {φ : Point n → Fin n → ℝ} {x : Point n} (hg : MetricC2At g x) (hφ : PotentialC2At φ x)
    (heq : ∀ᶠ z in 𝓝 x, (g z).det ≠ 0 → (∀ μ, maxwellDiv g φ z μ = 0) ∧ ∀ i k, ricci g z i k = κ * emTensor g φ z i k)
    (hdet : ∃ᶠ z in 𝓝 x, (g z).det ≠ 0) :
    (∀ μ, maxwellStar g φ x μ = 0) ∧ ∀ i k, fieldStarSign κ g φ x i k = 0 := by
  obtain ⟨h1, h2⟩ := cont_star κ hg hφ
  have hfr := hdet.and_eventually (heq.and (c2_near hg))
  constructor
  · intro μ
    refine (isClosed_singleton (x := (0 : ℝ))).mem_of_frequently_of_tendsto (hfr.mono fun z hz => ?_) (h1 μ).tendsto
    rw [Set.mem_singleton_iff, maxwell_eq g φ hz.1, (hz.2.1 hz.1).1 μ, mul_zero]
  · intro i k
    refine (isClosed_singleton (x := (0 : ℝ))).mem_of_frequently_of_tendsto (hfr.mono fun z hz => ?_) (h2 i k).tendsto
    rw [Set.mem_singleton_iff, fieldSign_eq κ φ hz.2.2 hz.1, (hz.2.1 hz.1).2 i k, sub_self, mul_zero]

/-! ## 2. The static spherically symmetric metric -/

lemma inv_gStatic {A B C : ℝ → ℝ} {z : Point 4} (hA : A (z 0) ≠ 0) (hB : B (z 0) ≠ 0) (hC : C (z 0) ≠ 0) (hs : Real.sin (z 1) ≠ 0) :
    invMetric (gStatic A B C) z
      = Matrix.diagonal ![-(A (z 0))⁻¹, -(B (z 0))⁻¹, -(B (z 0) * Real.sin (z 1) ^ 2)⁻¹, (C (z 0))⁻¹] := by
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  rw [gStatic, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [hA, hB, hC]
  field_simp

lemma det_gStatic (A B C : ℝ → ℝ) (z : Point 4) :
    (gStatic A B C z).det = -(A (z 0) * B (z 0) ^ 2 * C (z 0) * Real.sin (z 1) ^ 2) := by
  simp [gStatic, Matrix.det_diagonal, Fin.prod_univ_four]; ring

lemma pderiv_two {f h : ℝ → ℝ} {f' h' : ℝ} (x : Point 4) (c : Fin 4) (hf : HasDerivAt f f' (x 0)) (hh : HasDerivAt h h' (x 1)) :
    pderiv (fun z : Point 4 => f (z 0) * h (z 1)) c x = if c = 0 then f' * h (x 1) else if c = 1 then f (x 0) * h' else 0 := by
  have d0 : DifferentiableAt ℝ (fun z : Point 4 => f (z 0)) x :=
    (hf.comp_hasFDerivAt x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt).differentiableAt
  have d1 : DifferentiableAt ℝ (fun z : Point 4 => h (z 1)) x :=
    (hh.comp_hasFDerivAt x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt).differentiableAt
  rw [pderiv_mul' d0 d1, pderiv_coord 0 c x hf, pderiv_coord 1 c x hh]
  fin_cases c <;> simp

/-- The derivatives `∂_c g_μμ`. -/
noncomputable def dS (A1 B B1 C1 : ℝ) (t : ℝ) (μ c : Fin 4) : ℝ :=
  ![![-A1, 0, 0, 0], ![-B1, 0, 0, 0], ![-(B1 * Real.sin t ^ 2), -(B * (2 * Real.sin t * Real.cos t)), 0, 0], ![C1, 0, 0, 0]] μ c

lemma pderiv_gStatic {A B C : ℝ → ℝ} {A1 B1 C1 : ℝ} {z : Point 4} (hA : HasDerivAt A A1 (z 0)) (hB : HasDerivAt B B1 (z 0))
    (hC : HasDerivAt C C1 (z 0)) (μ ν c : Fin 4) :
    pderiv (fun y => gStatic A B C y μ ν) c z = if μ = ν then dS A1 (B (z 0)) B1 C1 (z 1) μ c else 0 := by
  by_cases h : μ = ν
  · subst h
    rw [ite_eq_left rfl]
    have hs : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (z 1) * Real.cos (z 1)) (z 1) := by
      convert (Real.hasDerivAt_sin (z 1)).pow 2 using 1; ring
    fin_cases μ
    · change pderiv (fun y : Point 4 => -A (y 0)) c z = _
      rw [pderiv_neg, pderiv_coord 0 c z hA]; fin_cases c <;> simp [dS]
    · change pderiv (fun y : Point 4 => -B (y 0)) c z = _
      rw [pderiv_neg, pderiv_coord 0 c z hB]; fin_cases c <;> simp [dS]
    · change pderiv (fun y : Point 4 => -(B (y 0) * Real.sin (y 1) ^ 2)) c z = _
      rw [pderiv_neg, pderiv_two z c hB hs]; fin_cases c <;> simp [dS]
    · change pderiv (fun y : Point 4 => C (y 0)) c z = _
      rw [pderiv_coord 0 c z hC]; fin_cases c <;> simp [dS]
  · rw [ite_eq_right h]
    have : (fun y : Point 4 => gStatic A B C y μ ν) = fun _ => 0 := by funext y; simp [gStatic, Matrix.diagonal, h]
    rw [this, pderiv_const]

/-- `Γ^σ_μν = pS · qS`: the factor that depends on `x₁`. -/
noncomputable def pS (A A1 B B1 C C1 : ℝ) (μ ν σ : Fin 4) : ℝ :=
  ![![![A1 / (2 * A), 0, 0, 0], ![0, B1 / (2 * B), 0, 0], ![0, 0, B1 / (2 * B), 0], ![0, 0, 0, C1 / (2 * C)]],
    ![![0, B1 / (2 * B), 0, 0], ![-(B1 / (2 * A)), 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]],
    ![![0, 0, B1 / (2 * B), 0], ![0, 0, 1, 0], ![-(B1 / (2 * A)), 1, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, C1 / (2 * C)], ![0, 0, 0, 0], ![0, 0, 0, 0], ![C1 / (2 * A), 0, 0, 0]]] μ ν σ

/-- The factor of `Γ^σ_μν` that depends on `θ`. -/
noncomputable def qS (t : ℝ) (μ ν σ : Fin 4) : ℝ :=
  ![![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]],
    ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, Real.cos t / Real.sin t, 1], ![1, 1, 1, 1]],
    ![![1, 1, 1, 1], ![1, 1, Real.cos t / Real.sin t, 1], ![Real.sin t ^ 2, -(Real.sin t * Real.cos t), 1, 1], ![1, 1, 1, 1]],
    ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]] μ ν σ

/-- The derivative of `pS`. -/
noncomputable def pS' (A A1 A2 B B1 B2 C C1 C2 : ℝ) (μ ν σ : Fin 4) : ℝ :=
  let a := (A2 * A - A1 * A1) / (2 * A ^ 2)
  let b := (B2 * B - B1 * B1) / (2 * B ^ 2)
  let c := (C2 * C - C1 * C1) / (2 * C ^ 2)
  let d := (B2 * A - B1 * A1) / (2 * A ^ 2)
  let e := (C2 * A - C1 * A1) / (2 * A ^ 2)
  ![![![a, 0, 0, 0], ![0, b, 0, 0], ![0, 0, b, 0], ![0, 0, 0, c]],
    ![![0, b, 0, 0], ![-d, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, b, 0], ![0, 0, 0, 0], ![-d, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, c], ![0, 0, 0, 0], ![0, 0, 0, 0], ![e, 0, 0, 0]]] μ ν σ

/-- The derivative of `qS`. -/
noncomputable def qS' (t : ℝ) (μ ν σ : Fin 4) : ℝ :=
  ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -(1 / Real.sin t ^ 2), 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, -(1 / Real.sin t ^ 2), 0],
      ![2 * Real.sin t * Real.cos t, -(Real.cos t ^ 2 - Real.sin t ^ 2), 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]] μ ν σ

lemma chr_gStatic {A B C : ℝ → ℝ} {A1 B1 C1 : ℝ} {z : Point 4} (hA : HasDerivAt A A1 (z 0)) (hB : HasDerivAt B B1 (z 0))
    (hC : HasDerivAt C C1 (z 0)) (hA0 : A (z 0) ≠ 0) (hB0 : B (z 0) ≠ 0) (hC0 : C (z 0) ≠ 0) (hs : Real.sin (z 1) ≠ 0) (μ ν σ : Fin 4) :
    christoffel2 (gStatic A B C) μ ν σ z = pS (A (z 0)) A1 (B (z 0)) B1 (C (z 0)) C1 μ ν σ * qS (z 1) μ ν σ := by
  simp only [christoffel2, christoffel1, inv_gStatic hA0 hB0 hC0 hs, pderiv_gStatic hA hB hC]
  fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> simp [Matrix.diagonal, dS, pS, qS] <;> field_simp

/-- The data of a static spherically symmetric field near `x`: `A`, `B`, `C`, their first derivatives near `x₁` and their second derivatives at `x₁`. -/
structure SData (A B C A1 B1 C1 : ℝ → ℝ) (A2 B2 C2 : ℝ) (x : Point 4) : Prop where
  dA : ∀ᶠ s in 𝓝 (x 0), HasDerivAt A (A1 s) s
  dB : ∀ᶠ s in 𝓝 (x 0), HasDerivAt B (B1 s) s
  dC : ∀ᶠ s in 𝓝 (x 0), HasDerivAt C (C1 s) s
  dA1 : HasDerivAt A1 A2 (x 0)
  dB1 : HasDerivAt B1 B2 (x 0)
  dC1 : HasDerivAt C1 C2 (x 0)
  hA : A (x 0) ≠ 0
  hB : B (x 0) ≠ 0
  hC : C (x 0) ≠ 0
  hs : Real.sin (x 1) ≠ 0

section
variable {A B C A1 B1 C1 : ℝ → ℝ} {A2 B2 C2 : ℝ} {x : Point 4}

lemma SData.chr (h : SData A B C A1 B1 C1 A2 B2 C2 x) (μ ν σ : Fin 4) :
    christoffel2 (gStatic A B C) μ ν σ x = pS (A (x 0)) (A1 (x 0)) (B (x 0)) (B1 (x 0)) (C (x 0)) (C1 (x 0)) μ ν σ * qS (x 1) μ ν σ :=
  chr_gStatic h.dA.self_of_nhds h.dB.self_of_nhds h.dC.self_of_nhds h.hA h.hB h.hC h.hs μ ν σ

lemma SData.dchr (h : SData A B C A1 B1 C1 A2 B2 C2 x) (μ ν σ c : Fin 4) :
    pderiv (christoffel2 (gStatic A B C) μ ν σ) c x =
      if c = 0 then pS' (A (x 0)) (A1 (x 0)) A2 (B (x 0)) (B1 (x 0)) B2 (C (x 0)) (C1 (x 0)) C2 μ ν σ * qS (x 1) μ ν σ
      else if c = 1 then pS (A (x 0)) (A1 (x 0)) (B (x 0)) (B1 (x 0)) (C (x 0)) (C1 (x 0)) μ ν σ * qS' (x 1) μ ν σ else 0 := by
  have t0 : Tendsto (fun z : Point 4 => z 0) (𝓝 x) (𝓝 (x 0)) := (continuous_apply 0).tendsto x
  have t1 : Tendsto (fun z : Point 4 => Real.sin (z 1)) (𝓝 x) (𝓝 (Real.sin (x 1))) :=
    (Real.continuous_sin.comp (continuous_apply 1)).tendsto x
  have cA := h.dA.self_of_nhds
  have cB := h.dB.self_of_nhds
  have cC := h.dC.self_of_nhds
  have hev : christoffel2 (gStatic A B C) μ ν σ =ᶠ[𝓝 x]
      fun z => (fun s => pS (A s) (A1 s) (B s) (B1 s) (C s) (C1 s) μ ν σ) (z 0) * (fun t => qS t μ ν σ) (z 1) := by
    filter_upwards [t0.eventually h.dA, t0.eventually h.dB, t0.eventually h.dC, (cA.continuousAt.tendsto.comp t0).eventually_ne h.hA,
      (cB.continuousAt.tendsto.comp t0).eventually_ne h.hB, (cC.continuousAt.tendsto.comp t0).eventually_ne h.hC, t1.eventually_ne h.hs]
      with z h1 h2 h3 h4 h5 h6 h7
    exact chr_gStatic h1 h2 h3 h4 h5 h6 h7 μ ν σ
  have quot : ∀ {f g : ℝ → ℝ} {f' g' : ℝ}, HasDerivAt f f' (x 0) → HasDerivAt g g' (x 0) → g (x 0) ≠ 0 →
      HasDerivAt (fun s => f s / (2 * g s)) ((f' * g (x 0) - f (x 0) * g') / (2 * g (x 0) ^ 2)) (x 0) := by
    intro f g f' g' hf hg h0
    convert hf.div (hg.const_mul 2) (mul_ne_zero two_ne_zero h0) using 1
    field_simp
  have hp : HasDerivAt (fun s => pS (A s) (A1 s) (B s) (B1 s) (C s) (C1 s) μ ν σ)
      (pS' (A (x 0)) (A1 (x 0)) A2 (B (x 0)) (B1 (x 0)) B2 (C (x 0)) (C1 (x 0)) C2 μ ν σ) (x 0) := by
    have k0 := hasDerivAt_const (x 0) (0 : ℝ)
    have k1 := hasDerivAt_const (x 0) (1 : ℝ)
    have a := quot h.dA1 cA h.hA
    have b := quot h.dB1 cB h.hB
    have c := quot h.dC1 cC h.hC
    have d := (quot h.dB1 cA h.hA).neg
    have e := quot h.dC1 cA h.hA
    fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> first | exact k0 | exact k1 | exact a | exact b | exact c | exact d | exact e
  have hq : HasDerivAt (fun t => qS t μ ν σ) (qS' (x 1) μ ν σ) (x 1) := by
    have k1 := hasDerivAt_const (x 1) (1 : ℝ)
    have hS := Real.hasDerivAt_sin (x 1)
    have hC' := Real.hasDerivAt_cos (x 1)
    have a : HasDerivAt (fun t => Real.cos t / Real.sin t) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
      convert hC'.div hS h.hs using 1
      have := Real.sin_sq_add_cos_sq (x 1)
      have hs := h.hs
      field_simp
      linear_combination this
    have b : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
      convert hS.pow 2 using 1; ring
    have c : HasDerivAt (fun t => -(Real.sin t * Real.cos t)) (-(Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2)) (x 1) := by
      convert (hS.mul hC').neg using 1; ring
    fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> first | exact k1 | exact a | exact b | exact c
  rw [pderiv_congr_nhds hev, pderiv_two x c hp hq]

/-- The Ricci tensor of `gStatic A B C`, as a function of the values of `A`, `B`, `C` and their derivatives. -/
noncomputable def ricS (A A1 B B1 B2 C C1 C2 t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R1 := -1 + B2 / (2 * A) + B1 * C1 / (4 * A * C) - A1 * B1 / (4 * A ^ 2)
  Matrix.diagonal ![C2 / (2 * C) - C1 ^ 2 / (4 * C ^ 2) + B2 / B - B1 ^ 2 / (2 * B ^ 2) - A1 * C1 / (4 * A * C) - A1 * B1 / (2 * A * B),
    R1, Real.sin t ^ 2 * R1,
    -(C2 / (2 * A)) + C1 ^ 2 / (4 * A * C) - B1 * C1 / (2 * A * B) + A1 * C1 / (4 * A ^ 2)]

lemma SData.ricci_eq (h : SData A B C A1 B1 C1 A2 B2 C2 x) (i k : Fin 4) :
    ricci (gStatic A B C) x i k = ricS (A (x 0)) (A1 (x 0)) (B (x 0)) (B1 (x 0)) B2 (C (x 0)) (C1 (x 0)) C2 (x 1) i k := by
  have hA := h.hA
  have hB := h.hB
  have hC := h.hC
  have hs := h.hs
  have hcos : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  simp only [ricci, riemann, h.chr, h.dchr, Fin.sum_univ_four]
  generalize A (x 0) = a at *
  generalize B (x 0) = b at *
  generalize C (x 0) = c at *
  generalize A1 (x 0) = a1
  generalize B1 (x 0) = b1
  generalize C1 (x 0) = c1
  fin_cases i <;> fin_cases k <;> simp [pS, qS, pS', qS', ricS] <;> field_simp <;> (try rw [hcos]) <;> ring

/-! ## 3. The electrostatic field -/

lemma field_static {P : ℝ → ℝ} {P1 : ℝ} {z : Point 4} (hP : HasDerivAt P P1 (z 0)) (μ ν : Fin 4) :
    fieldTensor (potStatic P) z μ ν = if μ = 3 ∧ ν = 0 then P1 else if μ = 0 ∧ ν = 3 then -P1 else 0 := by
  have h3 : ∀ c, pderiv (fun y : Point 4 => potStatic P y 3) c z = if c = 0 then P1 else 0 := fun c => pderiv_coord 0 c z hP
  have h0 : ∀ μ : Fin 4, μ ≠ 3 → ∀ c, pderiv (fun y : Point 4 => potStatic P y μ) c z = 0 := by
    intro μ hμ c
    have : (fun y : Point 4 => potStatic P y μ) = fun _ => 0 := by funext y; fin_cases μ <;> simp_all [potStatic]
    rw [this, pderiv_const]
  simp only [fieldTensor, Matrix.of_apply]
  by_cases hμ : μ = 3 <;> by_cases hν : ν = 3
  · subst hμ; subst hν; simp
  · subst hμ; rw [h3, h0 ν hν]; simp
  · subst hν; rw [h3, h0 μ hμ]; by_cases h : μ = 0 <;> simp [h]
  · rw [h0 ν hν, h0 μ hμ]; simp [hμ, hν]

lemma pderiv_field_static {P P1 : ℝ → ℝ} {P2 : ℝ} (hP : ∀ᶠ s in 𝓝 (x 0), HasDerivAt P (P1 s) s) (hP1 : HasDerivAt P1 P2 (x 0)) (μ ν c : Fin 4) :
    pderiv (fun z => fieldTensor (potStatic P) z μ ν) c x
      = if c = 0 then (if μ = 3 ∧ ν = 0 then P2 else if μ = 0 ∧ ν = 3 then -P2 else 0) else 0 := by
  have t0 : Tendsto (fun z : Point 4 => z 0) (𝓝 x) (𝓝 (x 0)) := (continuous_apply 0).tendsto x
  have hev : (fun z => fieldTensor (potStatic P) z μ ν) =ᶠ[𝓝 x]
      fun z => (fun s => if μ = 3 ∧ ν = 0 then P1 s else if μ = 0 ∧ ν = 3 then -P1 s else 0) (z 0) := by
    filter_upwards [t0.eventually hP] with z hz
    exact field_static hz μ ν
  rw [pderiv_congr_nhds hev]
  refine pderiv_coord (f := fun s => if μ = 3 ∧ ν = 0 then P1 s else if μ = 0 ∧ ν = 3 then -P1 s else 0)
    (d := if μ = 3 ∧ ν = 0 then P2 else if μ = 0 ∧ ν = 3 then -P2 else 0) 0 c x ?_
  split_ifs
  · exact hP1
  · exact hP1.neg
  · exact hasDerivAt_const _ _

lemma SData.maxwell (h : SData A B C A1 B1 C1 A2 B2 C2 x) {P P1 : ℝ → ℝ} {P2 : ℝ}
    (hP : ∀ᶠ s in 𝓝 (x 0), HasDerivAt P (P1 s) s) (hP1 : HasDerivAt P1 P2 (x 0))
    (heq : P2 + P1 (x 0) * (B1 (x 0) / B (x 0) - A1 (x 0) / (2 * A (x 0)) - C1 (x 0) / (2 * C (x 0))) = 0) (μ : Fin 4) :
    maxwellDiv (gStatic A B C) (potStatic P) x μ = 0 := by
  have hA := h.hA
  have hB := h.hB
  have hC := h.hC
  have hs := h.hs
  simp only [maxwellDiv, covDerivTensor2, pderiv_field_static hP hP1, field_static hP.self_of_nhds, h.chr, inv_gStatic hA hB hC hs]
  generalize A (x 0) = a at *
  generalize B (x 0) = b at *
  generalize C (x 0) = c at *
  generalize A1 (x 0) = a1 at *
  generalize B1 (x 0) = b1 at *
  generalize C1 (x 0) = c1 at *
  generalize P1 (x 0) = p1 at *
  have e : P2 = -(p1 * (b1 / b - a1 / (2 * a) - c1 / (2 * c))) := by linear_combination heq
  subst e
  fin_cases μ <;> simp [Fin.sum_univ_four, Matrix.diagonal, pS, qS] <;> field_simp <;> ring

/-- The energy tensor (7) of the electrostatic field. -/
lemma SData.em (h : SData A B C A1 B1 C1 A2 B2 C2 x) {P : ℝ → ℝ} {P1 : ℝ} (hP : HasDerivAt P P1 (x 0)) (i k : Fin 4) :
    emTensor (gStatic A B C) (potStatic P) x i k
      = Matrix.diagonal ![-(P1 ^ 2 / (2 * C (x 0))), B (x 0) * P1 ^ 2 / (2 * A (x 0) * C (x 0)),
          Real.sin (x 1) ^ 2 * (B (x 0) * P1 ^ 2 / (2 * A (x 0) * C (x 0))), P1 ^ 2 / (2 * A (x 0))] i k := by
  have hA := h.hA
  have hB := h.hB
  have hC := h.hC
  have hs := h.hs
  simp only [emTensor, fieldSq, fieldProd, field_static hP, inv_gStatic hA hB hC hs, gStatic]
  generalize A (x 0) = a at *
  generalize B (x 0) = b at *
  generalize C (x 0) = c at *
  fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_four, Matrix.diagonal] <;> field_simp <;> ring

/-- `R_ik = κ T_ik` for a static spherically symmetric field, from the three equations between `A`, `B`, `C` and `P`. -/
lemma SData.einstein (h : SData A B C A1 B1 C1 A2 B2 C2 x) {P : ℝ → ℝ} {P1 κ : ℝ} (hP : HasDerivAt P P1 (x 0))
    (e0 : C2 / (2 * C (x 0)) - C1 (x 0) ^ 2 / (4 * C (x 0) ^ 2) + B2 / B (x 0) - B1 (x 0) ^ 2 / (2 * B (x 0) ^ 2)
      - A1 (x 0) * C1 (x 0) / (4 * A (x 0) * C (x 0)) - A1 (x 0) * B1 (x 0) / (2 * A (x 0) * B (x 0)) = -(κ * (P1 ^ 2 / (2 * C (x 0)))))
    (e1 : -1 + B2 / (2 * A (x 0)) + B1 (x 0) * C1 (x 0) / (4 * A (x 0) * C (x 0)) - A1 (x 0) * B1 (x 0) / (4 * A (x 0) ^ 2)
      = κ * (B (x 0) * P1 ^ 2 / (2 * A (x 0) * C (x 0))))
    (e3 : -(C2 / (2 * A (x 0))) + C1 (x 0) ^ 2 / (4 * A (x 0) * C (x 0)) - B1 (x 0) * C1 (x 0) / (2 * A (x 0) * B (x 0))
      + A1 (x 0) * C1 (x 0) / (4 * A (x 0) ^ 2) = κ * (P1 ^ 2 / (2 * A (x 0)))) (i k : Fin 4) :
    ricci (gStatic A B C) x i k = κ * emTensor (gStatic A B C) (potStatic P) x i k := by
  rw [h.ricci_eq, h.em hP]
  simp only [ricS]
  rw [e0, e1, e3]
  fin_cases i <;> fin_cases k <;> simp [Matrix.diagonal] <;> ring

end

end Einstein1935.EinsteinRosen
