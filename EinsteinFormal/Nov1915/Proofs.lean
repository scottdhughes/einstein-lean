import EinsteinFormal.Nov1915.Statements

/-!
# Proofs of (6) and (13) of *Zur allgemeinen Relativitätstheorie* (4 November 1915)

Proves the statements of `EinsteinFormal.Nov1915.Statements`: `eq6 : Eq6`, `eq13 : Eq13`, `eq12_13 : Eq12_13`.

The proofs have two layers.
* Algebra (`alg6`, `alg13`): at one point, each identity is a polynomial identity in the values of
  g^μν and the first and second derivatives of the g_μν, given their symmetries. These are proved
  over arbitrary real arrays by expanding every bound index over `Fin 4` (the free indices stay
  symbolic), putting symmetric arrays in a canonical index order with `simp`, and `ring`.
* Calculus: the facts that turn the paper's derivatives into those arrays: linearity and the
  product rule for ∂/∂x_c, symmetry of second derivatives (Schwarz), the derivative of g^μν obtained
  from Σ_k g_ik g^kj = δ_ij, and Jacobi's formula ∂g/∂x_c = Σ (adjugate)·∂g_μν/∂x_c for the
  determinant g, which Mathlib does not have.
-/

namespace Einstein1915.Nov4

open Filter Topology Finset

/-! ## Algebra at a point -/

/-- The algebra of the second equality in (6). -/
theorem alg6 (Gi : Fin 4 → Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hGi : ∀ a b, Gi a b = Gi b a) (hD : ∀ a b c, D a b c = D b a c) (τ : Fin 4) :
    ∑ α, ∑ s, Gi s α * (D s α τ + D τ α s - D s τ α) = ∑ α, ∑ s, Gi s α * D s α τ := by
  simp only [Fin.sum_univ_four]
  simp only [hGi, hD]
  ring

/-- The algebra of the first (13). `Gi` stands for g^μν, `D a b c` for ∂g_ab/∂x_c and
`D2 a b c d` for ∂²g_ab/∂x_c∂x_d at one point; `dGi` is ∂g^σα/∂x_c = −Σ g^σp ∂g_pq/∂x_c g^qα. -/
theorem alg13 (Gi : Fin 4 → Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hGi : ∀ a b, Gi a b = Gi b a) (hD : ∀ a b c, D a b c = D b a c)
    (hD2 : ∀ a b c d, D2 a b c d = D2 b a c d) (hD2' : ∀ a b c d, D2 a b c d = D2 a b d c)
    (i k l m : Fin 4) :
    let B := fun μ ν α => 1 / 2 * (D μ α ν + D ν α μ - D μ ν α)
    let dB := fun μ ν α c => 1 / 2 * (D2 μ α ν c + D2 ν α μ c - D2 μ ν α c)
    let C := fun μ ν σ => ∑ α, Gi σ α * B μ ν α
    let dGi := fun σ α c => -∑ p, ∑ q, Gi σ p * D p q c * Gi q α
    let dC := fun μ ν σ c => ∑ α, (dGi σ α c * B μ ν α + Gi σ α * dB μ ν α c)
    let Rm := fun i k l m => 1 / 2 * (D2 i m k l + D2 k l i m - D2 i l k m - D2 m k l i)
      + ∑ ρ, ∑ σ, Gi ρ σ * (B i m ρ * B k l σ - B i l ρ * B k m σ)
    ∑ ρ, Gi k ρ * Rm i ρ l m
      = dC i l k m - dC i m k l + ∑ ρ, (C i l ρ * C ρ m k - C i m ρ * C ρ l k) := by
  intro B dB C dGi dC Rm
  simp only [B, dB, C, dGi, dC, Rm, Fin.sum_univ_four]
  simp only [hGi, hD, hD2, hD2']
  ring

/-- Jacobi's formula, the algebraic half: the derivative of Σ_σ sgn σ Π_j A_{σj, j} along a
direction with components `w`, written as a sum over the product rule, is Σ (adjugate A)_ik w_ki. -/
theorem jacobi_sum (A : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ univ.erase i, A (σ j) j) * w (σ i) i
      = ∑ i, ∑ k, A.adjugate i k * w k i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Matrix.cramer_apply A (fun k => w k i) i
  rw [Matrix.cramer_eq_adjugate_mulVec] at h
  simp only [Matrix.mulVec, dotProduct] at h
  rw [h, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Matrix.updateCol_self,
    Finset.prod_congr rfl fun j hj => Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  ring

theorem inv_apply_eq (A : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    A⁻¹ a b = (A.det)⁻¹ * A.adjugate a b := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]

theorem adjugate_apply_eq {A : Matrix (Fin 4) (Fin 4) ℝ} (h : A.det ≠ 0) (a b : Fin 4) :
    A.adjugate a b = A.det * A⁻¹ a b := by
  rw [inv_apply_eq]; field_simp

theorem inv_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ a b, A a b = A b a) (a b : Fin 4) :
    A⁻¹ a b = A⁻¹ b a := by
  have hA : Matrix.transpose A = A := by ext a b; exact h b a
  have := congrFun (congrFun (Matrix.transpose_nonsing_inv A) b) a
  rw [hA, Matrix.transpose_apply] at this
  exact this

/-! ## Calculus of ∂/∂x_c -/

variable {x : Pt}

theorem pd_eq_of_eventuallyEq {f h : Pt → ℝ} (hfh : f =ᶠ[𝓝 x] h) (c : Fin 4) :
    pd f c x = pd h c x := by
  simp only [pd, hfh.fderiv_eq]

theorem pd_const (r : ℝ) (c : Fin 4) : pd (fun _ => r) c x = 0 := by
  simp [pd]

theorem pd_add {f h : Pt → ℝ} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (c : Fin 4) : pd (fun y => f y + h y) c x = pd f c x + pd h c x := by
  simp only [pd, fderiv_fun_add hf hh, add_apply]

theorem pd_sub {f h : Pt → ℝ} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (c : Fin 4) : pd (fun y => f y - h y) c x = pd f c x - pd h c x := by
  simp only [pd, fderiv_fun_sub hf hh, sub_apply]

theorem pd_neg (f : Pt → ℝ) (c : Fin 4) : pd (fun y => -f y) c x = -pd f c x := by
  simp only [pd, fderiv_fun_neg, neg_apply]

theorem pd_const_mul {f : Pt → ℝ} (hf : DifferentiableAt ℝ f x) (r : ℝ) (c : Fin 4) :
    pd (fun y => r * f y) c x = r * pd f c x := by
  simp only [pd, fderiv_const_mul hf r, smul_apply, smul_eq_mul]

theorem pd_mul {f h : Pt → ℝ} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (c : Fin 4) : pd (fun y => f y * h y) c x = f x * pd h c x + h x * pd f c x := by
  simp only [pd, fderiv_fun_mul hf hh, add_apply,
    smul_apply, smul_eq_mul]

theorem pd_sum {F : Fin 4 → Pt → ℝ} (hF : ∀ i, DifferentiableAt ℝ (F i) x) (c : Fin 4) :
    pd (fun y => ∑ i, F i y) c x = ∑ i, pd (F i) c x := by
  simp only [pd, fderiv_fun_sum (fun i _ => hF i), _root_.sum_apply]

theorem pd_log {f : Pt → ℝ} (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) (c : Fin 4) :
    pd (fun y => Real.log (f y)) c x = (f x)⁻¹ * pd f c x := by
  simp only [pd, (hf.hasFDerivAt.log hx).fderiv, smul_apply, smul_eq_mul]

theorem differentiableAt_fderiv {f : Pt → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem differentiableAt_pd {f : Pt → ℝ} (hf : ContDiffAt ℝ 2 f x) (a : Fin 4) :
    DifferentiableAt ℝ (pd f a) x :=
  (differentiableAt_fderiv hf).clm_apply (differentiableAt_const _)

theorem pd2_eq {f : Pt → ℝ} (hf : ContDiffAt ℝ 2 f x) (a b : Fin 4) :
    pd2 f a b x = fderiv ℝ (fderiv ℝ f) x (Pi.single b 1) (Pi.single a 1) := by
  show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single a 1)) x (Pi.single b 1) = _
  rw [fderiv_clm_apply (differentiableAt_fderiv hf) (differentiableAt_const _)]
  simp

/-- Schwarz: the order of the two derivatives does not matter. -/
theorem pd2_comm {f : Pt → ℝ} (hf : ContDiffAt ℝ 2 f x) (a b : Fin 4) :
    pd2 f a b x = pd2 f b a x := by
  rw [pd2_eq hf, pd2_eq hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

/-! ## The determinant and the inverse of a field of matrices -/

theorem hasFDerivAt_det {M : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) :
    HasFDerivAt (fun y => (M y).det)
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ∑ i, (∏ j ∈ univ.erase i, M x (σ j) j) • fderiv ℝ (fun y => M y (σ i) i) x) x := by
  have : (fun y => (M y).det)
      = fun y => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M y (σ i) i := by
    funext y; exact Matrix.det_apply' (M y)
  rw [this]
  exact HasFDerivAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd fun i _ => (hM (σ i) i).hasFDerivAt).const_mul _

theorem differentiableAt_det {M : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x :=
  (hasFDerivAt_det hM).differentiableAt

/-- Jacobi's formula: ∂g/∂x_c = Σ_ik (adjugate g)_ik ∂g_ki/∂x_c. -/
theorem pd_det {M : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) (c : Fin 4) :
    pd (fun y => (M y).det) c x = ∑ i, ∑ k, (M x).adjugate i k * pd (fun y => M y k i) c x := by
  rw [pd, (hasFDerivAt_det hM).fderiv]
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
  exact jacobi_sum (M x) (fun k i => pd (fun y => M y k i) c x)

theorem differentiableAt_inv {M : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) (hdet : (M x).det ≠ 0) (a b : Fin 4) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) x := by
  simp_rw [inv_apply_eq, Matrix.adjugate_apply]
  refine ((differentiableAt_det hM).fun_inv hdet).fun_mul (differentiableAt_det fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hM i j

/-- The derivative of g^ab, from Σ_k g_ik g^kj = δ_ij: ∂g^ab/∂x_c = −Σ_pq g^ap ∂g_pq/∂x_c g^qb. -/
theorem pd_inv {M : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U) (hx : x ∈ U)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) (hdet : ∀ y ∈ U, (M y).det ≠ 0)
    (a b c : Fin 4) :
    pd (fun y => (M y)⁻¹ a b) c x
      = -∑ p, ∑ q, (M x)⁻¹ a p * pd (fun y => M y p q) c x * (M x)⁻¹ q b := by
  have hI := differentiableAt_inv hM (hdet x hx)
  have key : ∀ i j, ∑ k, (M x i k * pd (fun y => (M y)⁻¹ k j) c x
      + (M x)⁻¹ k j * pd (fun y => M y i k) c x) = 0 := by
    intro i j
    have hev : (fun y => ∑ k, M y i k * (M y)⁻¹ k j)
        =ᶠ[𝓝 x] fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet y hy))]
    have h1 := pd_eq_of_eventuallyEq hev c
    rw [pd_sum (fun k => (hM i k).fun_mul (hI k j)), pd_const] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ => (pd_mul (hM i k) (hI k j) c).symm
  set X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k j => pd (fun y => (M y)⁻¹ k j) c x
  set Dm : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k => pd (fun y => M y i k) c x
  have hmat : M x * X + Dm * (M x)⁻¹ = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, X, Dm, Matrix.of_apply]
    rw [← key i j, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hinv := Matrix.nonsing_inv_mul (M x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hX : X = -((M x)⁻¹ * Dm * (M x)⁻¹) := by
    calc X = (M x)⁻¹ * M x * X := by rw [hinv, Matrix.one_mul]
      _ = (M x)⁻¹ * (M x * X) := by rw [Matrix.mul_assoc]
      _ = (M x)⁻¹ * (-(Dm * (M x)⁻¹)) := by rw [eq_neg_of_add_eq_zero_left hmat]
      _ = _ := by rw [Matrix.mul_neg, Matrix.mul_assoc]
  have := congrFun (congrFun hX a) b
  simp only [X, Dm, Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul] at this
  rw [this, Finset.sum_comm]

/-! ## The symbols of the paper at a point -/

section Field

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}

theorem pd_symm (hU : IsOpen U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) {y : Pt} (hy : y ∈ U)
    (μ ν c : Fin 4) : pd (fun z => g z μ ν) c y = pd (fun z => g z ν μ) c y :=
  pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hy] with z hz using hs z hz μ ν) c

theorem pd2_symm (hU : IsOpen U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hx : x ∈ U)
    (μ ν a b : Fin 4) : pd2 (fun z => g z μ ν) a b x = pd2 (fun z => g z ν μ) a b x :=
  pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hx] with z hz using pd_symm hU hs hz μ ν a) b

theorem differentiableAt_br (hC2 : ∀ μ ν, ContDiffAt ℝ 2 (fun y => g y μ ν) x) (μ ν α : Fin 4) :
    DifferentiableAt ℝ (br g μ ν α) x :=
  ((((differentiableAt_pd (hC2 μ α) ν).add (differentiableAt_pd (hC2 ν α) μ)).sub
    (differentiableAt_pd (hC2 μ ν) α)).const_mul _ :)

theorem pd_br (hC2 : ∀ μ ν, ContDiffAt ℝ 2 (fun y => g y μ ν) x) (μ ν α c : Fin 4) :
    pd (br g μ ν α) c x = 1 / 2 * (pd2 (fun y => g y μ α) ν c x + pd2 (fun y => g y ν α) μ c x
      - pd2 (fun y => g y μ ν) α c x) := by
  have h1 := differentiableAt_pd (hC2 μ α) ν
  have h2 := differentiableAt_pd (hC2 ν α) μ
  have h3 := differentiableAt_pd (hC2 μ ν) α
  have h12 : DifferentiableAt ℝ (fun y => pd (fun y => g y μ α) ν y + pd (fun y => g y ν α) μ y) x :=
    h1.add h2
  have h123 : DifferentiableAt ℝ (fun y => pd (fun y => g y μ α) ν y + pd (fun y => g y ν α) μ y
      - pd (fun y => g y μ ν) α y) x := h12.sub h3
  show pd (fun y => 1 / 2 * (pd (fun y => g y μ α) ν y + pd (fun y => g y ν α) μ y
    - pd (fun y => g y μ ν) α y)) c x = _
  rw [pd_const_mul h123, pd_sub h12 h3, pd_add h1 h2]
  rfl

theorem pd_chr (hU : IsOpen U) (hx : x ∈ U) (hC2 : ∀ μ ν, ContDiffAt ℝ 2 (fun y => g y μ ν) x)
    (hdet : ∀ y ∈ U, (g y).det ≠ 0) (μ ν σ c : Fin 4) :
    pd (chr g μ ν σ) c x = ∑ α, ((-∑ p, ∑ q, (g x)⁻¹ σ p * pd (fun y => g y p q) c x * (g x)⁻¹ q α)
      * br g μ ν α x + (g x)⁻¹ σ α * (1 / 2 * (pd2 (fun y => g y μ α) ν c x
        + pd2 (fun y => g y ν α) μ c x - pd2 (fun y => g y μ ν) α c x))) := by
  have hG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => (hC2 i j).differentiableAt two_ne_zero
  have hI := differentiableAt_inv hG (hdet x hx)
  show pd (fun y => ∑ α, (g y)⁻¹ σ α * br g μ ν α y) c x = _
  rw [pd_sum fun α => (hI σ α).fun_mul (differentiableAt_br hC2 μ ν α)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pd_mul (hI σ α) (differentiableAt_br hC2 μ ν α), pd_inv hU hx hG hdet, pd_br hC2]
  ring

end Field

/-! ## The statements -/

theorem eq13 : Eq13 := by
  intro U g hU hC2 hs hdet x hx i k l m
  have hC2x : ∀ μ ν, ContDiffAt ℝ 2 (fun y => g y μ ν) x :=
    fun μ ν => (hC2 μ ν).contDiffAt (hU.mem_nhds hx)
  have h := alg13 (fun a b => (g x)⁻¹ a b) (fun a b c => pd (fun y => g y a b) c x)
    (fun a b c d => pd2 (fun y => g y a b) c d x) (inv_symm (hs x hx))
    (fun a b c => pd_symm hU hs hx a b c) (fun a b c d => pd2_symm hU hs hx a b c d)
    (fun a b c d => pd2_comm (hC2x a b) c d) i k l m
  rw [pd_chr hU hx hC2x hdet, pd_chr hU hx hC2x hdet]
  exact h

theorem eq12_13 : Eq12_13 := by
  intro U g hU hC2 hs hdet x hx i m
  have h13 := fun l => eq13 U g hU hC2 hs hdet x hx i l l m
  refine ⟨?_, ?_⟩
  · simp only [ricci, curly]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ρ _ => by
      rw [inv_symm (hs x hx) ρ l]
  · rw [Finset.sum_congr rfl fun l _ => h13 l]
    simp only [R13a, S13b, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring

theorem eq6 : Eq6 := by
  intro U g hU hC1 hs hdet x hx τ
  have hG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => ((hC1 i j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hD := fun a b c => pd_symm hU hs hx a b c
  have hGi := inv_symm (hs x hx)
  have hd0 : (g x).det ≠ 0 := (hdet x hx).ne
  refine ⟨?_, ?_, ?_⟩
  · simp only [chr, br, Fin.sum_univ_four]
    ring
  · rw [alg6 (fun a b => (g x)⁻¹ a b) (fun a b c => pd (fun y => g y a b) c x) hGi hD τ]
  · have hev : (fun y => Real.log (Real.sqrt (-(g y).det)))
        =ᶠ[𝓝 x] fun y => 1 / 2 * Real.log (-(g y).det) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [Real.log_sqrt (by linarith [hdet y hy])]
      ring
    have hneg : DifferentiableAt ℝ (fun y => -(g y).det) x := (differentiableAt_det hG).neg
    have hne : -(g x).det ≠ 0 := neg_ne_zero.mpr hd0
    have hlog : DifferentiableAt ℝ (fun y => Real.log (-(g y).det)) x := hneg.log hne
    rw [pd_eq_of_eventuallyEq hev, pd_const_mul hlog, pd_log hneg hne, pd_neg, pd_det hG]
    simp only [adjugate_apply_eq hd0]
    have hsum : ∑ i, ∑ k, (g x).det * (g x)⁻¹ i k * pd (fun y => g y k i) τ x
        = (g x).det * ∑ α, ∑ s, (g x)⁻¹ s α * pd (fun y => g y s α) τ x := by
      simp only [Fin.sum_univ_four]
      simp only [hGi, hD]
      ring
    rw [hsum]
    field_simp

/-! ## The hypotheses can be met -/

/-- The constant field diag(−1, −1, −1, 1) on all of coordinate space satisfies the hypotheses of
`Eq6`, `Eq13` and `Eq12_13`, so they are not vacuous. -/
theorem hypotheses_satisfiable :
    let η : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun _ => Matrix.diagonal ![-1, -1, -1, 1]
    IsOpen (Set.univ : Set Pt) ∧ (∀ μ ν, ContDiffOn ℝ 2 (fun y => η y μ ν) Set.univ)
      ∧ (∀ y ∈ Set.univ, ∀ μ ν, η y μ ν = η y ν μ) ∧ (∀ y ∈ Set.univ, (η y).det < 0) := by
  intro η
  refine ⟨isOpen_univ, fun μ ν => contDiffOn_const, fun y _ μ ν => ?_, fun y _ => ?_⟩
  · simp only [η, Matrix.diagonal_apply]
    by_cases h : μ = ν
    · subst h; rfl
    · simp [h, Ne.symm h]
  · simp [η, Matrix.det_diagonal, Fin.prod_univ_four]

end Einstein1915.Nov4
