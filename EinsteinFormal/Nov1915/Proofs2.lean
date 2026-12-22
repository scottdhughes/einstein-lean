import EinsteinFormal.Nov1915.Proofs
import EinsteinFormal.Nov1915.Statements2

/-!
# Proofs of the other pointwise identities of §§ 1–3 (4 November 1915)

Proves the statements of `EinsteinFormal.Nov1915.Statements2` with the calculus layer of
`EinsteinFormal.Nov1915.Proofs`. New here: contracting g^μν against g_μν (`inv_contract`, `lower_contract`), which the
identities with mixed tensors and lowered divergences need and which `ring` cannot see, and the symmetry of {μν, σ} in
μν on an open set (`chr_symm`).
-/

namespace Einstein1915.Nov4

open Filter Topology Finset

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {x : Pt}

/-! ## Contracting g^μν with g_μν -/

/-- Σ_σ g^τσ Σ_μ g_σμ v_μ = v_τ. -/
theorem inv_contract (h : (g x).det ≠ 0) (v : Fin 4 → ℝ) (τ : Fin 4) :
    ∑ σ, (g x)⁻¹ τ σ * ∑ μ, g x σ μ * v μ = v τ := by
  have := congrFun (Matrix.mulVec_mulVec v (g x)⁻¹ (g x)) τ
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec] at this
  simpa [Matrix.mulVec, dotProduct] using this

/-- Σ_μ g_σμ Σ_α g^μα b_α = b_σ. -/
theorem lower_contract (h : (g x).det ≠ 0) (b : Fin 4 → ℝ) (σ : Fin 4) :
    ∑ μ, g x σ μ * ∑ α, (g x)⁻¹ μ α * b α = b σ := by
  have := congrFun (Matrix.mulVec_mulVec b (g x) (g x)⁻¹) σ
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec] at this
  simpa [Matrix.mulVec, dotProduct] using this

/-- Lowering {sτ, μ} gives [sτ, σ]: Σ_μ g_σμ {sτ, μ} = [sτ, σ]. -/
theorem lower_chr (h : (g x).det ≠ 0) (s τ σ : Fin 4) :
    ∑ μ, g x σ μ * chr g s τ μ x = br g s τ σ x :=
  lower_contract h (fun α => br g s τ α x) σ

theorem chr_symm (hU : IsOpen U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hx : x ∈ U)
    (μ ν σ : Fin 4) : chr g μ ν σ x = chr g ν μ σ x := by
  simp only [chr, br]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pd_symm hU hs hx μ ν α]
  ring

/-! ## (5), (5a), (7), (8), (9) -/

theorem eq5_5a : Eq5_5a := by
  intro U g hU hC1 hs hdet l A x hx α
  have h6 : ∀ τ, ∑ s, chr g s τ s x = pd (fun y => Real.log (Real.sqrt (-(g y).det))) τ x := by
    intro τ
    obtain ⟨h1, h2, h3⟩ := eq6 U g hU hC1 hs hdet x hx τ
    rw [h1, h2, h3]
  unfold div5 div5a
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => by rw [← Finset.sum_mul, h6]

theorem differentiableAt_sqrt (hG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hneg : (g x).det < 0) : DifferentiableAt ℝ (fun y => Real.sqrt (-(g y).det)) x := by
  have hd : DifferentiableAt ℝ (fun y => -(g y).det) x := (differentiableAt_det hG).neg
  exact hd.sqrt (neg_pos.mpr hneg).ne'

/-- ∂√−g/∂x_c = √−g ∂ lg √−g/∂x_c. -/
theorem pd_sqrt (hG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) (hneg : (g x).det < 0)
    (c : Fin 4) :
    pd (fun y => Real.sqrt (-(g y).det)) c x
      = Real.sqrt (-(g x).det) * pd (fun y => Real.log (Real.sqrt (-(g y).det))) c x := by
  have hpos : 0 < Real.sqrt (-(g x).det) := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
  rw [pd_log (f := fun y => Real.sqrt (-(g y).det)) (differentiableAt_sqrt hG hneg) hpos.ne']
  field_simp

theorem eq7 : Eq7 := by
  intro U g hU hC1 hs hdet A hA x hx α
  have hG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => ((hC1 i j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have h5a : div5a g 0 (fun _ μ => A μ) α x = ∑ μ, pd (A μ) μ x := by
    simp [div5a]
  refine ⟨?_, h5a⟩
  rw [eq5_5a U g hU hC1 hs hdet 0 _ x hx α, h5a]
  have hpos : 0 < Real.sqrt (-(g x).det) := Real.sqrt_pos.mpr (by linarith [hdet x hx])
  simp only [pd_mul (differentiableAt_sqrt hG (hdet x hx)) (hA _ x hx), pd_sqrt hG (hdet x hx),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  field_simp

/-- Σ_sτ {sτ, μ} A^{τs} = 0 for an antisymmetric A, by the symmetry of {sτ, μ} in s and τ. -/
theorem sum_chr_antisymm (hU : IsOpen U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hx : x ∈ U)
    {A : Fin 4 → Fin 4 → Pt → ℝ} (hA : ∀ μ ν, A μ ν x = -A ν μ x) (μ : Fin 4) :
    ∑ s, ∑ τ, chr g s τ μ x * A τ s x = 0 := by
  have h : ∑ s, ∑ τ, chr g s τ μ x * A τ s x = -∑ s, ∑ τ, chr g s τ μ x * A τ s x := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [chr_symm hU hs hx τ s μ, hA s τ]
    ring
  linarith

theorem div5a_one (A : Fin 4 → Fin 4 → Pt → ℝ) (μ : Fin 4) :
    div5a g 1 (fun α ν => A (α 0) ν) ![μ] x
      = ∑ s, pd (A μ s) s x + ∑ s, ∑ τ, chr g s τ μ x * A τ s x := by
  simp [div5a]

theorem eq8 : Eq8 := by
  intro U g hU hC1 hs hdet A hA x hx hanti μ
  have hG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => ((hC1 i j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have h8 : div5a g 1 (fun α ν => A (α 0) ν) ![μ] x = ∑ ν, pd (A μ ν) ν x := by
    rw [div5a_one, sum_chr_antisymm hU hs hx hanti μ, add_zero]
  refine ⟨h8, ?_⟩
  rw [eq5_5a U g hU hC1 hs hdet 1 _ x hx ![μ], h8]
  have hpos : 0 < Real.sqrt (-(g x).det) := Real.sqrt_pos.mpr (by linarith [hdet x hx])
  simp only [pd_mul (hA _ _ x hx) (differentiableAt_sqrt hG (hdet x hx)), pd_sqrt hG (hdet x hx),
    Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.cons_val_zero]
  refine Finset.sum_congr rfl fun ν _ => ?_
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem eq9 : Eq9 := by
  intro U g hU hC1 hs hdet A hA x hx hsymA σ
  have hG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => ((hC1 i j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hd := hdet x hx
  have hGs := hs x hx
  have hGi := inv_symm hGs
  have hD := fun a b c => pd_symm hU hs hx a b c
  -- ∂A^ν_σ/∂x_ν by the product rule
  have h1 : ∑ ν, pd (mixed g A ν σ) ν x = ∑ ν, ∑ μ, (g x σ μ * pd (A μ ν) ν x
      + A μ ν x * pd (fun y => g y σ μ) ν x) := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    show pd (fun y => ∑ μ, g y σ μ * A μ ν y) ν x = _
    rw [pd_sum fun μ => (hG σ μ).fun_mul (hA μ ν x hx)]
    exact Finset.sum_congr rfl fun μ _ => pd_mul (hG σ μ) (hA μ ν x hx) ν
  -- Σ_τ g^τμ A^ν_τ = A^μν
  have h2 : ∑ μ, ∑ ν, ∑ τ, (g x)⁻¹ τ μ * pd (fun y => g y μ ν) σ x * mixed g A ν τ x
      = ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ x * A μ ν x := by
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have := inv_contract hd (fun ρ => A ρ ν x) μ
    simp only [mixed] at this ⊢
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [hGi τ μ]; ring
  -- Σ_μ g_μσ {sτ, μ} = [sτ, σ]
  have h3 : ∑ μ, g x μ σ * div5a g 1 (fun α ν => A (α 0) ν) ![μ] x
      = ∑ μ, g x μ σ * ∑ s, pd (A μ s) s x + ∑ s, ∑ τ, br g s τ σ x * A τ s x := by
    simp only [div5a_one, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← lower_chr hd s τ σ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => by rw [hGs μ σ]; ring
  rw [h1, h2, h3]
  simp only [br, Fin.sum_univ_four]
  simp only [hGs, hD, hsymA]
  ring

/-! ## (11) -/

/-- The algebra of (11), with `Gi` for g^μν, `D a b c` for ∂g_ab/∂x_c, `D2 a b c d` for
∂²g_ab/∂x_c∂x_d. -/
theorem alg11 (Gi : Fin 4 → Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hGi : ∀ a b, Gi a b = Gi b a) (hD : ∀ a b c, D a b c = D b a c)
    (hD2 : ∀ a b c d, D2 a b c d = D2 b a c d) (hD2' : ∀ a b c d, D2 a b c d = D2 a b d c)
    (i k l m : Fin 4) :
    let B := fun μ ν α => 1 / 2 * (D μ α ν + D ν α μ - D μ ν α)
    let Rm := fun i k l m => 1 / 2 * (D2 i m k l + D2 k l i m - D2 i l k m - D2 m k l i)
      + ∑ ρ, ∑ σ, Gi ρ σ * (B i m ρ * B k l σ - B i l ρ * B k m σ)
    Rm i k l m = Rm l m i k ∧ Rm i k l m = -Rm k i l m := by
  intro B Rm
  simp only [B, Rm, Fin.sum_univ_four]
  simp only [hGi, hD, hD2, hD2']
  constructor <;> ring

theorem eq11 : Eq11 := by
  intro U g hU hC2 hs hdet x hx i k l m
  have hC2x : ∀ μ ν, ContDiffAt ℝ 2 (fun y => g y μ ν) x :=
    fun μ ν => (hC2 μ ν).contDiffAt (hU.mem_nhds hx)
  exact alg11 (fun a b => (g x)⁻¹ a b) (fun a b c => pd (fun y => g y a b) c x)
    (fun a b c d => pd2 (fun y => g y a b) c d x) (inv_symm (hs x hx))
    (fun a b c => pd_symm hU hs hx a b c) (fun a b c d => pd2_symm hU hs hx a b c d)
    (fun a b c d => pd2_comm (hC2x a b) c d) i k l m

/-! ## (14), (14a) -/

theorem eq14_783 : Eq14_783 := by
  intro U g hU hC1 hs hdet T x hx hT σ
  have hd := hdet x hx
  have hGs := hs x hx
  have hGi := inv_symm hGs
  have hD := fun a b c => pd_symm hU hs hx a b c
  have hL : ∑ μ, ∑ τ, ∑ ν, (g x)⁻¹ τ μ * pd (fun y => g y μ ν) σ x * mixed g T ν τ x
      = ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ x * T μ ν x := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have := inv_contract hd (fun ρ => T ρ ν x) μ
    simp only [mixed] at this ⊢
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [hGi τ μ]; ring
  have hR : ∑ ν, ∑ τ, chr g σ ν τ x * mixed g T ν τ x = ∑ ν, ∑ ρ, br g σ ν ρ x * T ρ ν x := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [mixed, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← lower_chr hd σ ν ρ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ _ => by rw [hGs τ ρ]; ring
  rw [hL, hR]
  simp only [br, Fin.sum_univ_four]
  simp only [hD, hT]
  ring

/-- The two right-hand sides of (14a)'s equivalence agree: −Σ_αβ Γ^α_σβ T^β_α equals the
(14) term. No derivative of T occurs, so `eq14a` does not depend on the value `pd` gives one. -/
theorem eq14a_rhs (hU : IsOpen U) (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0)
    (T : Fin 4 → Fin 4 → Pt → ℝ) (hx : x ∈ U) (hT : ∀ μ ν, T μ ν x = T ν μ x) (σ : Fin 4) :
    -∑ α, ∑ β, Γ g σ β α x * mixed g T β α x
      = 1 / 2 * ∑ μ, ∑ τ, ∑ ν, (g x)⁻¹ τ μ * pd (fun y => g y μ ν) σ x * mixed g T ν τ x := by
  rw [eq14_783 U g hU hC1 hs hdet T x hx hT σ]
  simp only [Γ, neg_mul, Finset.sum_neg_distrib, neg_neg]
  exact Finset.sum_comm

theorem eq14a : Eq14a := by
  intro U g hU hC1 hs hdet T x hx hT σ
  rw [eq14a_rhs hU hC1 hs hdet T hx hT σ]

/-! ## (15), (16a) -/

theorem eq15 : Eq15 := by
  intro g x μ ν σ
  refine ⟨rfl, rfl, ?_⟩
  rw [neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [br]
  ring

theorem eq15b : Eq15b := by
  intro U g hU hC1 hs hdet x hx u a
  have hd := hdet x hx
  have hΓ : ∀ τ, ∑ μ, ∑ ν, Γ g μ ν τ x * u μ * u ν = -∑ μ, ∑ ν, chr g μ ν τ x * u μ * u ν := by
    intro τ
    simp only [Γ, neg_mul, Finset.sum_neg_distrib]
  have h23b : (∀ τ, a τ + ∑ μ, ∑ ν, chr g μ ν τ x * u μ * u ν = 0)
      ↔ ∀ τ, a τ = ∑ μ, ∑ ν, Γ g μ ν τ x * u μ * u ν := by
    simp only [hΓ, eq_neg_iff_add_eq_zero]
  refine ⟨h23b, ?_⟩
  rw [← h23b]
  constructor
  · intro h τ
    -- multiply (23a) by g^τσ and sum over σ
    have hσ : ∀ σ, ∑ μ, g x σ μ * a μ = -∑ μ, ∑ ν, br g μ ν σ x * u μ * u ν :=
      fun σ => eq_neg_of_add_eq_zero_left (h σ)
    have := inv_contract hd a τ
    rw [Finset.sum_congr rfl fun σ _ => by rw [hσ σ]] at this
    rw [← this]
    simp only [chr, Finset.mul_sum, Finset.sum_mul, mul_neg, Finset.sum_neg_distrib]
    rw [neg_add_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by ring
  · intro h σ
    have ha : ∀ μ, a μ = -∑ α, ∑ β, chr g α β μ x * u α * u β :=
      fun μ => eq_neg_of_add_eq_zero_left (h μ)
    simp only [ha, ← lower_chr hd, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.sum_mul]
    rw [neg_add_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ => by ring

theorem eq16a : Eq16a := by
  intro U g hU hC2 hs hdet x hx μ ν
  have hpd : ∑ α, pd (Γ g μ ν α) α x = -∑ α, pd (chr g μ ν α) α x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ => pd_neg (chr g μ ν α) α
  have hq : ∑ α, ∑ β, Γ g μ β α x * Γ g ν α β x = ∑ l, ∑ ρ, chr g μ l ρ x * chr g ρ ν l x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    simp only [Γ, neg_mul_neg]
    rw [chr_symm hU hs hx ν α β]
  rw [hpd, hq]
  rfl

end Einstein1915.Nov4
