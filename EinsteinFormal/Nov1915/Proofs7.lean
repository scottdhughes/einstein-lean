import EinsteinFormal.Nov1915.Proofs6
import EinsteinFormal.Nov1915.Statements7

/-!
# Proofs of the statements for § 4 of the 4 November 1915 paper (p. 786)

Proves `EinsteinFormal.Nov1915.Statements7` on the calculus layer of the earlier legs:
* `EqJet`: ∂g^{αβ} from leg 1's `pd_inv`, then the product rule once more for ∂²g^{αβ}; Γ is the jet expression by
  definition; the left side of (16a) by `pd_br`; that of (22a) by leg 3's `Lag_jet`.
* The first-order statements: each jet expression is homogeneous in (∂g, ∂²g) (`jbr_smul`, …, `jL16a_smul`), so
  along the ray it is s · G(s) with G continuous (`fun_prop`), and its derivative at 0 is G(0) (`ray_deriv`).
  For (16b) the value G(0) = −Σ η^{αβ} ∂[μν, β]/∂x_α becomes ½ Σ η^{αβ} E_αβμν by `alg16b`: η is cancelled from
  the first-order ∂(22) (`Matrix.eq_zero_of_mulVec_eq_zero`), which with Schwarz's symmetry kills two of the three
  terms of ∂[μν, β]/∂x_α.
* (22) ⟹ the first display: Schwarz, then ∂/∂x_α of Σ_β ∂g^{αβ}/∂x_β, which is 0 on U.
* The substitutions: the Jacobian matrix from `HasFDerivAt` of each component, then expansion along the first row.
* `eq22_786_jet`: where (22) holds on U, the first-order hypothesis of (16b) is the first-order part of an expression
  that vanishes exactly.
-/

namespace Einstein1915.Nov4

open Filter Topology Finset

/-! ## The jet expressions are the field expressions (`EqJet`) -/

section Field

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
  (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
  (hdet : ∀ y ∈ U, (g y).det ≠ 0)
include hU hC2 hdet

/-- ∂g^{αβ}/∂x_c is `jdH` at the jet (leg 1's `pd_inv`). -/
theorem pd_inv_j {y : Pt} (hy : y ∈ U) (c α β : Fin 4) :
    pd (fun z => (g z)⁻¹ α β) c y = jdH (g y)⁻¹ (jD g y) c α β :=
  pd_inv hU hy (fun i j => (C2at hU hC2 hy i j).differentiableAt two_ne_zero) hdet α β c

/-- ∂²g^{αβ}/∂x_c∂x_d is `jddH` at the jet: ∂/∂x_d of `pd_inv_j` by the product rule. -/
theorem pd2_inv_j {x : Pt} (hx : x ∈ U) (c d α β : Fin 4) :
    pd2 (fun z => (g z)⁻¹ α β) c d x = jddH (g x)⁻¹ (jD g x) (jE g x) c d α β := by
  have hI : ∀ i j, DifferentiableAt ℝ (fun z => (g z)⁻¹ i j) x := inv_d hU hC2 hdet hx
  have hP : ∀ i j, DifferentiableAt ℝ (pd (fun y => g y i j) c) x :=
    fun i j => differentiableAt_pd (C2at hU hC2 hx i j) c
  have hev : pd (fun z => (g z)⁻¹ α β) c
      =ᶠ[𝓝 x] fun z => -∑ ρ, ∑ σ, (g z)⁻¹ α ρ * pd (fun y => g y ρ σ) c z * (g z)⁻¹ σ β := by
    filter_upwards [hU.mem_nhds hx] with z hz using pd_inv_j hU hC2 hdet hz c α β
  rw [pd2, pd_eq_of_eventuallyEq hev, pd_neg,
    pd_sum2 (fun ρ σ => ((hI α ρ).fun_mul (hP ρ σ)).fun_mul (hI σ β))]
  simp only [jddH]
  refine congrArg Neg.neg ?_
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun σ _ => ?_
  rw [pd_mul ((hI α ρ).fun_mul (hP ρ σ)) (hI σ β), pd_mul (hI α ρ) (hP ρ σ),
    pd_inv_j hU hC2 hdet hx d α ρ, pd_inv_j hU hC2 hdet hx d σ β]
  simp only [jE, jD, pd2]
  ring

/-- The left side of (16a) is `jL16a` at the jet. -/
theorem L16a_j {x : Pt} (hx : x ∈ U) (μ ν : Fin 4) :
    L16a g μ ν x = jL16a (g x)⁻¹ (jD g x) (jE g x) μ ν := by
  have hC : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x := C2at hU hC2 hx
  have hI := inv_d hU hC2 hdet hx
  have hpdΓ : ∀ α, pd (Γ g μ ν α) α x = -∑ β, (jdH (g x)⁻¹ (jD g x) α α β * jbr (jD g x) μ ν β
      + (g x)⁻¹ α β * jdbr (jE g x) μ ν β α) := by
    intro α
    show pd (fun y => -∑ β, (g y)⁻¹ α β * br g μ ν β y) α x = _
    rw [pd_neg, pd_sum (F := fun β y => (g y)⁻¹ α β * br g μ ν β y)
      (fun β => (hI α β).fun_mul (differentiableAt_br hC μ ν β))]
    refine congrArg Neg.neg ?_
    refine sum_congr rfl fun β _ => ?_
    rw [pd_mul (hI α β) (differentiableAt_br hC μ ν β), pd_br hC, pd_inv_j hU hC2 hdet hx]
    simp only [jbr, jdbr, jE, jD, br]
    ring
  simp only [L16a, jL16a, hpdΓ]
  rw [sum_neg_distrib]
  rfl

/-- The left side of (22a) is `jlhs22` at the jet (𝔏 by leg 3's `Lag_jet`). -/
theorem lhs22_j (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) {x : Pt} (hx : x ∈ U) :
    lhs22 g x = jlhs22 (g x)⁻¹ (jD g x) (jE g x) := by
  rw [lhs22, Lag_jet hU (C1_of_C2 hU hC2) hs hdet hx]
  simp only [pd2_inv_j hU hC2 hdet hx]
  rfl

end Field

theorem eqJet : EqJet := fun _ _ hU hC2 hs hdet _ hx =>
  ⟨fun c α β => pd_inv_j hU hC2 hdet hx c α β, fun c d α β => pd2_inv_j hU hC2 hdet hx c d α β,
    fun _ _ _ => rfl, fun μ ν => L16a_j hU hC2 hdet hx μ ν, lhs22_j hU hC2 hdet hs hx⟩

/-! ## (22) of p. 786 implies the first display -/

theorem eq22_786 : Eq22_786 := by
  intro U g hU hC2 _ hdet h22 x hx
  have hI2 := inv_C2 hU hC2 hdet hx
  calc ∑ α, ∑ β, pd2 (fun y => (g y)⁻¹ α β) α β x
      = ∑ α, ∑ β, pd (pd (fun y => (g y)⁻¹ α β) β) α x :=
        sum_congr rfl fun α _ => sum_congr rfl fun β _ => pd2_comm (hI2 α β) α β
    _ = ∑ α, pd (fun y => ∑ β, pd (fun z => (g z)⁻¹ α β) β y) α x :=
        sum_congr rfl fun α _ => (pd_sum (F := fun β => pd (fun z => (g z)⁻¹ α β) β)
          (fun β => differentiableAt_pd (hI2 α β) β) α).symm
    _ = ∑ α, pd (fun _ => (0 : ℝ)) α x := by
        refine sum_congr rfl fun α _ => pd_eq_of_eventuallyEq ?_ α
        filter_upwards [hU.mem_nhds hx] with y hy using h22 y hy α
    _ = 0 := by simp only [pd_const, sum_const_zero]

/-! ## First order along a ray of jets -/

/-- A function s ↦ s G(s) with G continuous at 0 has derivative G(0) at 0. -/
theorem ray_deriv {f G : ℝ → ℝ} (hf : ∀ s, f s = s * G s) (hG : ContinuousAt G 0) :
    HasDerivAt f (G 0) 0 := by
  rw [hasDerivAt_iff_isLittleO]
  have : (fun s : ℝ => f s - f 0 - (s - 0) • G 0) = fun s => s * (G s - G 0) := by
    funext s; simp only [hf, zero_mul, sub_zero, smul_eq_mul]; ring
  rw [this]
  have hc : ContinuousAt (fun s => G s - G 0) 0 := hG.sub continuousAt_const
  have ht : Tendsto (fun s : ℝ => G s - G 0) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto
  simpa using (Asymptotics.isBigO_refl (fun s : ℝ => s) (𝓝 0)).mul_isLittleO
    ((Asymptotics.isLittleO_one_iff ℝ).mpr ht)

section Ray

variable (H : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
  (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (s : ℝ)

/-! Homogeneity: scaling (∂g, ∂²g) by s scales each expression's parts by powers of s. -/

theorem jbr_smul (μ ν α : Fin 4) : jbr (s • D) μ ν α = s * jbr D μ ν α := by
  simp only [jbr, Pi.smul_apply, smul_eq_mul]; ring

theorem jdbr_smul (μ ν α c : Fin 4) : jdbr (s • E) μ ν α c = s * jdbr E μ ν α c := by
  simp only [jdbr, Pi.smul_apply, smul_eq_mul]; ring

theorem jΓ_smul (μ ν σ : Fin 4) : jΓ H (s • D) μ ν σ = s * jΓ H D μ ν σ := by
  simp only [jΓ, jbr_smul, Fin.sum_univ_four]; ring

theorem jdH_smul (c α β : Fin 4) : jdH H (s • D) c α β = s * jdH H D c α β := by
  simp only [jdH, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring

/-- The part of ∂²g^{αβ} of first order in the jet: −Σ g^{αρ} ∂²g_ρσ g^{σβ}. -/
noncomputable def jddH1 (c d α β : Fin 4) : ℝ := -∑ ρ, ∑ σ, H α ρ * E c d ρ σ * H σ β

/-- The rest of ∂²g^{αβ}, quadratic in ∂g_μν. -/
noncomputable def jddH2 (c d α β : Fin 4) : ℝ :=
  -∑ ρ, ∑ σ, (jdH H D d α ρ * D c ρ σ * H σ β + H α ρ * D c ρ σ * jdH H D d σ β)

/-- ∂²g^{αβ} along the ray: s times (first-order part + s times the rest). -/
theorem jddH_smul (c d α β : Fin 4) :
    jddH H (s • D) (s • E) c d α β = s * (jddH1 H E c d α β + s * jddH2 H D c d α β) := by
  simp only [jddH, jddH1, jddH2, jdH_smul, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring

/-- The left side of (16a) along the ray: s times a polynomial whose value at s = 0 is −Σ g^{αβ} ∂[μν, β]/∂x_α. -/
theorem jL16a_smul (μ ν : Fin 4) :
    jL16a H (s • D) (s • E) μ ν = s * (-∑ α, ∑ β, (s * jdH H D α α β * jbr D μ ν β
      + H α β * jdbr E μ ν β α) + s * ∑ α, ∑ β, jΓ H D μ β α * jΓ H D ν α β) := by
  simp only [jL16a, jdH_smul, jbr_smul, jdbr_smul, jΓ_smul, Fin.sum_univ_four]; ring

end Ray

/-- The algebra of (16b): where the first-order ∂(22) vanishes, −Σ η^{αβ} ∂[μν, β]/∂x_α is ½ Σ η^{αβ} E_αβμν. -/
theorem alg16b (η : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hη : ∀ a b, η a b = η b a) (hdet : η.det ≠ 0) (hE : ∀ a b μ ν, E a b μ ν = E b a μ ν)
    (hc : ∀ c α, ∑ β, ∑ ρ, ∑ σ, η α ρ * E β c ρ σ * η σ β = 0) (μ ν : Fin 4) :
    -∑ α, ∑ β, η α β * jdbr E μ ν β α = 1 / 2 * ∑ α, ∑ β, η α β * E α β μ ν := by
  have hw : ∀ c ρ, ∑ β, ∑ σ, E β c ρ σ * η σ β = 0 := by
    intro c
    have hmv : Matrix.mulVec η (fun ρ => ∑ β, ∑ σ, E β c ρ σ * η σ β) = 0 := by
      funext α
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Pi.zero_apply]
      rw [Finset.sum_comm, ← hc c α]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    exact fun ρ => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmv) ρ
  have hT : ∀ a b, ∑ α, ∑ β, η α β * E a α b β = 0 := by
    intro a b
    rw [← hw a b]
    exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by rw [hE a α, hη α β]; ring
  have hT3 : ∑ α, ∑ β, η α β * E β α μ ν = ∑ α, ∑ β, η α β * E α β μ ν :=
    sum_congr rfl fun α _ => sum_congr rfl fun β _ => by rw [hE β α]
  have key : -∑ α, ∑ β, η α β * jdbr E μ ν β α = -1 / 2 * ∑ α, ∑ β, η α β * E ν α μ β
      - 1 / 2 * ∑ α, ∑ β, η α β * E μ α ν β + 1 / 2 * ∑ α, ∑ β, η α β * E β α μ ν := by
    simp only [jdbr, Fin.sum_univ_four]; ring
  rw [key, hT ν μ, hT μ ν, hT3]; ring

set_option maxHeartbeats 1000000 in
theorem eq22a_first : Eq22a_first := by
  intro η H₁ D₁ E₁
  have hΓΓ : HasDerivAt (fun s : ℝ => ∑ σ, ∑ τ, ∑ α, ∑ β, (η + s • H₁) σ τ
      * jΓ (η + s • H₁) (s • D₁) σ β α * jΓ (η + s • H₁) (s • D₁) τ α β) 0 0 := by
    refine (ray_deriv (G := fun s => s * ∑ σ, ∑ τ, ∑ α, ∑ β, (η + s • H₁) σ τ
      * jΓ (η + s • H₁) D₁ σ β α * jΓ (η + s • H₁) D₁ τ α β) (fun s => ?_) ?_).congr_deriv (by simp)
    · simp only [jΓ_smul, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring
    · simp only [jΓ, jbr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact Continuous.continuousAt (by fun_prop)
  have hdd : HasDerivAt (fun s : ℝ => ∑ α, ∑ β, jddH (η + s • H₁) (s • D₁) (s • E₁) α β α β)
      (-∑ α, ∑ β, ∑ ρ, ∑ σ, η α ρ * E₁ α β ρ σ * η σ β) 0 := by
    refine (ray_deriv (G := fun s => ∑ α, ∑ β, (jddH1 (η + s • H₁) E₁ α β α β
      + s * jddH2 (η + s • H₁) D₁ α β α β)) (fun s => ?_) ?_).congr_deriv ?_
    · simp only [jddH_smul, Finset.mul_sum]
    · simp only [jddH1, jddH2, jdH, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact Continuous.continuousAt (by fun_prop)
    · simp only [zero_smul, add_zero, zero_mul, jddH1, sum_neg_distrib]
  refine ⟨hΓΓ, ?_, hdd⟩
  have := hdd.sub hΓΓ
  rw [sub_zero] at this
  exact this

set_option maxHeartbeats 1000000 in
theorem eq16b_786 : Eq16b_786 := by
  intro η H₁ D₁ E₁ hη hdet hE
  refine ⟨fun c α => ?_, fun hc μ ν => ?_, fun h1 μ ν κ T => ?_⟩
  · refine (ray_deriv (G := fun s => ∑ β, (jddH1 (η + s • H₁) E₁ β c α β
      + s * jddH2 (η + s • H₁) D₁ β c α β)) (fun s => ?_) ?_).congr_deriv ?_
    · simp only [jddH_smul, Finset.mul_sum]
    · simp only [jddH1, jddH2, jdH, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact Continuous.continuousAt (by fun_prop)
    · simp only [zero_smul, add_zero, zero_mul, jddH1, sum_neg_distrib]
  · refine (ray_deriv (G := fun s => -∑ α, ∑ β, (s * jdH (η + s • H₁) D₁ α α β * jbr D₁ μ ν β
      + (η + s • H₁) α β * jdbr E₁ μ ν β α) + s * ∑ α, ∑ β, jΓ (η + s • H₁) D₁ μ β α
        * jΓ (η + s • H₁) D₁ ν α β) (fun s => jL16a_smul _ _ _ s μ ν) ?_).congr_deriv ?_
    · simp only [jdH, jΓ, jbr, jdbr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact Continuous.continuousAt (by fun_prop)
    · simp only [zero_smul, add_zero, zero_mul, zero_add]
      exact alg16b η E₁ hη hdet hE hc μ ν
  · subst h1
    have hs : ∑ α, ∑ β, (-1 : Matrix (Fin 4) (Fin 4) ℝ) α β * E₁ α β μ ν = -∑ α, E₁ α α μ ν := by
      simp [Matrix.neg_apply, Matrix.one_apply]
    rw [hs]
    constructor <;> intro h <;> linarith

/-! ## The two substitutions of p. 786 -/

/-- ∂f/∂x_a from a Fréchet derivative. -/
theorem pd_of_hasFDerivAt {f : Pt → ℝ} {L : Pt →L[ℝ] ℝ} {p : Pt} (h : HasFDerivAt f L p) (a : Fin 4) :
    pd f a p = L (Pi.single a 1) := by
  rw [pd, h.fderiv]

/-- The derivative of z ↦ τ(t), t = z 3. -/
theorem hasFDerivAt_time {τ : ℝ → ℝ} {p : Pt} (hτ : DifferentiableAt ℝ τ (p 3)) :
    HasFDerivAt (fun z : Pt => τ (z 3))
      (deriv τ (p 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) p :=
  hτ.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_apply 3 p)

theorem eqRot : EqRot := by
  intro τ p hτ
  have hθ := hasFDerivAt_time hτ
  have r0 : HasFDerivAt (fun z : Pt => rot786 τ z 0) (_ : Pt →L[ℝ] ℝ) p :=
    ((hasFDerivAt_apply 0 p).mul hθ.cos).add ((hasFDerivAt_apply 1 p).mul hθ.sin)
  have r1 : HasFDerivAt (fun z : Pt => rot786 τ z 1) (_ : Pt →L[ℝ] ℝ) p :=
    ((hasFDerivAt_apply 0 p).mul hθ.sin).neg.add ((hasFDerivAt_apply 1 p).mul hθ.cos)
  have r2 : HasFDerivAt (fun z : Pt => rot786 τ z 2) (_ : Pt →L[ℝ] ℝ) p := hasFDerivAt_apply 2 p
  have r3 : HasFDerivAt (fun z : Pt => rot786 τ z 3) (_ : Pt →L[ℝ] ℝ) p := hasFDerivAt_apply 3 p
  have hJ : Nov11.jac (rot786 τ) p = !![Real.cos (τ (p 3)), Real.sin (τ (p 3)), 0,
      p 0 * (-Real.sin (τ (p 3)) * deriv τ (p 3)) + p 1 * (Real.cos (τ (p 3)) * deriv τ (p 3));
      -Real.sin (τ (p 3)), Real.cos (τ (p 3)), 0,
      -(p 0 * (Real.cos (τ (p 3)) * deriv τ (p 3))) + p 1 * (-Real.sin (τ (p 3)) * deriv τ (p 3));
      0, 0, 1, 0; 0, 0, 0, 1] := by
    ext μ a
    fin_cases μ <;> simp only [Nov11.jac, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue]
    · rw [pd_of_hasFDerivAt r0]; fin_cases a <;> simp <;> rfl
    · rw [pd_of_hasFDerivAt r1]; fin_cases a <;> simp <;> rfl
    · rw [pd_of_hasFDerivAt r2]; fin_cases a <;> simp
    · rw [pd_of_hasFDerivAt r3]; fin_cases a <;> simp
  rw [hJ, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  linear_combination Real.sin_sq_add_cos_sq (τ (p 3))

theorem eqShift : EqShift := by
  intro τ₁ τ₂ τ₃ p h1 h2 h3
  have r0 : HasFDerivAt (fun z : Pt => shift786 τ₁ τ₂ τ₃ z 0) (_ : Pt →L[ℝ] ℝ) p :=
    (hasFDerivAt_apply 0 p).sub (hasFDerivAt_time h1)
  have r1 : HasFDerivAt (fun z : Pt => shift786 τ₁ τ₂ τ₃ z 1) (_ : Pt →L[ℝ] ℝ) p :=
    (hasFDerivAt_apply 1 p).sub (hasFDerivAt_time h2)
  have r2 : HasFDerivAt (fun z : Pt => shift786 τ₁ τ₂ τ₃ z 2) (_ : Pt →L[ℝ] ℝ) p :=
    (hasFDerivAt_apply 2 p).sub (hasFDerivAt_time h3)
  have r3 : HasFDerivAt (fun z : Pt => shift786 τ₁ τ₂ τ₃ z 3) (_ : Pt →L[ℝ] ℝ) p := hasFDerivAt_apply 3 p
  have hJ : Nov11.jac (shift786 τ₁ τ₂ τ₃) p = !![1, 0, 0, -deriv τ₁ (p 3); 0, 1, 0, -deriv τ₂ (p 3);
      0, 0, 1, -deriv τ₃ (p 3); 0, 0, 0, 1] := by
    ext μ a
    fin_cases μ <;> simp only [Nov11.jac, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue]
    · rw [pd_of_hasFDerivAt r0]; fin_cases a <;> simp <;> rfl
    · rw [pd_of_hasFDerivAt r1]; fin_cases a <;> simp <;> rfl
    · rw [pd_of_hasFDerivAt r2]; fin_cases a <;> simp
    · rw [pd_of_hasFDerivAt r3]; fin_cases a <;> simp
  rw [hJ, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]

/-! ## Further corollary -/

/-- Where (22) of p. 786 holds on U, the expression whose first-order part `Eq16b_786` sets to 0 vanishes exactly: Σ_β
∂²g^{αβ}/∂x_β∂x_c = 0 at every x ∈ U, written at the jet. The hypothesis of (16b) is the first-order part of ∂/∂x_c of
(22), not of (22) itself. -/
theorem eq22_786_jet (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hdet : ∀ y ∈ U, (g y).det ≠ 0)
    (h22 : ∀ y ∈ U, ∀ α, ∑ β, pd (fun z => (g z)⁻¹ α β) β y = 0) (x : Pt) (hx : x ∈ U) (c α : Fin 4) :
    ∑ β, jddH (g x)⁻¹ (jD g x) (jE g x) β c α β = 0 := by
  have hI2 := inv_C2 hU hC2 hdet hx
  calc ∑ β, jddH (g x)⁻¹ (jD g x) (jE g x) β c α β
      = ∑ β, pd (pd (fun y => (g y)⁻¹ α β) β) c x :=
        sum_congr rfl fun β _ => (pd2_inv_j hU hC2 hdet hx β c α β).symm
    _ = pd (fun y => ∑ β, pd (fun z => (g z)⁻¹ α β) β y) c x :=
        (pd_sum (F := fun β => pd (fun z => (g z)⁻¹ α β) β) (fun β => differentiableAt_pd (hI2 α β) β) c).symm
    _ = pd (fun _ => (0 : ℝ)) c x :=
        pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hx] with y hy using h22 y hy α) c
    _ = 0 := pd_const 0 c

end Einstein1915.Nov4
