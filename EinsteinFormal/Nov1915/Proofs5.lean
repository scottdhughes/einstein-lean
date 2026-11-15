import EinsteinFormal.Nov1915.Proofs4
import EinsteinFormal.Nov1915.Statements5

/-!
# Proofs of the statements for (8)–(10) of the 25 November 1915 paper

Proves `EinsteinFormal.Nov1915.Statements5` by the paper's own route, on the calculus layer of the
4 November legs:
* (8) from the first display of p. 784 (`eq784a_id`) and the form (20a) of t^λ_σ (`pd_t8a`);
* (9) from (21) (`eq21`), whose last term vanishes where √−g = 1;
* (10) from the first display of p. 785 (`eq785a`) and the double divergence of (22) (`lhs22_div`,
  the step of leg 3's proof of `eq22`, repeated here as a lemma);
* `NoOtherAssumption` from (9) on U: then (10) holds, so (8) does by `Eq10`, so (7) does by `Eq8`. This runs
  the paper's two implications backwards, (10) ⟹ (8) ⟹ (7); no lemma of the Bianchi identity (leg 4) is used.
* `noOtherAssumption_printed`: the printed form, with (7) a premise, by the paper's directions.
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Filter Topology Finset

/-- Σ_m g^{im} g_mq = δ_iq. -/
theorem inv_mul_apply {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hd : (g x).det ≠ 0) (i q : Fin 4) :
    ∑ m, (g x)⁻¹ i m * g x m q = if i = q then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr hd)) i) q
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

/-- The trace of the right side of (8a) is 𝔏. -/
theorem trace8a (G : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ σ, (1 / 2 * (if σ = σ then (1 : ℝ) else 0) * ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * Γ μ β α * Γ ν α β
        - ∑ μ, ∑ ν, ∑ α, G μ ν * Γ μ σ α * Γ ν α σ)
      = ∑ σ, ∑ τ, ∑ α, ∑ β, G σ τ * Γ σ β α * Γ τ α β := by
  have h : ∑ σ, ∑ μ, ∑ ν, ∑ α, G μ ν * Γ μ σ α * Γ ν α σ
      = ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * Γ μ β α * Γ ν α β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]
  simp only [↓reduceIte, mul_one, Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Σ_ρναβ g^{ρν} Γ^α_ρβ Γ^β_να, which is 𝔏 along the field (`Lag_jet`). -/
noncomputable def GG (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ :=
  ∑ ρ, ∑ ν, ∑ α, ∑ β, (g y)⁻¹ ρ ν * Γ g ρ β α y * Γ g ν α β y

/-- The left side of the second display of p. 785 of 4 November:
Σ_αν ∂(g^{νλ} Γ^α_μν)/∂x_α − ½ δ^λ_μ Σ g^{ρν} Γ^α_ρβ Γ^β_να. -/
noncomputable def F785 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (l μ : Fin 4) (y : Pt) : ℝ :=
  div785 g l μ y - 1 / 2 * (if l = μ then 1 else 0) * GG g y

/-! ## Along a C² field -/

section Field2

set_option linter.unusedSectionVars false

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
  (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
  (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0)
include hU hC2 hs hdet

/-- t^λ_σ of (8a) is that of (20a). -/
theorem t8a_eq {y : Pt} (hy : y ∈ U) {κ : ℝ} (hκ : κ ≠ 0) (l σ : Fin 4) :
    t8a g κ l σ y = t20a g κ l σ y := by
  have h := (eq20b U g hU (C1_of_C2 hU hC2) hs hdet κ hκ y hy l σ).1
  rw [t8a, ← h]
  field_simp

theorem t20a_d {x : Pt} (hx : x ∈ U) (κ : ℝ) (l σ : Fin 4) : DifferentiableAt ℝ (t20a g κ l σ) x := by
  have hS : DifferentiableAt ℝ (fun y => ∑ μ, ∑ ν, gd g σ y μ ν * Γ g μ ν l y) x :=
    DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      (gd_d hU hC2 hdet hx σ μ ν).fun_mul (Γ_d hU hC2 hdet hx μ ν l)
  have hL1 : DifferentiableAt ℝ (fun y => Lag g y * (if l = σ then (1 : ℝ) else 0)) x :=
    (Lag_d hU hC2 hs hdet hx).fun_mul (differentiableAt_const _)
  exact (hL1.fun_sub hS).const_mul _

theorem t8a_d {x : Pt} (hx : x ∈ U) {κ : ℝ} (hκ : κ ≠ 0) (l σ : Fin 4) :
    DifferentiableAt ℝ (t8a g κ l σ) x :=
  (t20a_d hU hC2 hs hdet hx κ l σ).congr_of_eventuallyEq
    (by filter_upwards [hU.mem_nhds hx] with y hy using t8a_eq hU hC2 hs hdet hy hκ l σ)

/-- ∂t^λ_σ/∂x_λ, by (20a). -/
theorem pd_t8a {x : Pt} (hx : x ∈ U) {κ : ℝ} (hκ : κ ≠ 0) (l σ : Fin 4) :
    pd (t8a g κ l σ) l x = 1 / (2 * κ) * (pd (Lag g) l x * (if l = σ then 1 else 0)
      - ∑ μ, ∑ ν, pd (fun y => gd g σ y μ ν * Γ g μ ν l y) l x) := by
  rw [pd_eq_of_eventuallyEq
    (by filter_upwards [hU.mem_nhds hx] with y hy using t8a_eq hU hC2 hs hdet hy hκ l σ) l]
  have hS : DifferentiableAt ℝ (fun y => ∑ μ, ∑ ν, gd g σ y μ ν * Γ g μ ν l y) x :=
    DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      (gd_d hU hC2 hdet hx σ μ ν).fun_mul (Γ_d hU hC2 hdet hx μ ν l)
  have hL1 : DifferentiableAt ℝ (fun y => Lag g y * (if l = σ then (1 : ℝ) else 0)) x :=
    (Lag_d hU hC2 hs hdet hx).fun_mul (differentiableAt_const _)
  show pd (fun y => 1 / (2 * κ) * (Lag g y * (if l = σ then 1 else 0)
    - ∑ μ, ∑ ν, gd g σ y μ ν * Γ g μ ν l y)) l x = _
  rw [pd_const_mul (hL1.fun_sub hS), pd_sub hL1 hS, pd_mul (Lag_d hU hC2 hs hdet hx) (differentiableAt_const _),
    pd_const, pd_sum2 fun μ ν => (gd_d hU hC2 hdet hx σ μ ν).fun_mul (Γ_d hU hC2 hdet hx μ ν l)]
  ring

/-- The left side of (6) multiplied by ∂g^{im}/∂x_σ and summed is −2κ Σ_λ ∂t^λ_σ/∂x_λ. -/
theorem sum_dgL {x : Pt} (hx : x ∈ U) {κ : ℝ} (hκ : κ ≠ 0) (σ : Fin 4) :
    ∑ i, ∑ m, gd g σ x i m * L16a g i m x = -(2 * κ) * ∑ l, pd (t8a g κ l σ) l x := by
  rw [← eq784a_id hU hC2 hs hdet hx σ]
  simp only [pd_t8a hU hC2 hs hdet hx hκ, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp
  ring

/-- The left side of (6) multiplied by g^{νλ} and summed over ν: F^λ_μ + κ t^λ_μ (the first display of
p. 785 of 4 November, with (8a)). -/
theorem contr_L16a {y : Pt} (hy : y ∈ U) {κ : ℝ} (hκ : κ ≠ 0) (l μ : Fin 4) :
    ∑ ν, (g y)⁻¹ ν l * L16a g μ ν y = F785 g l μ y + κ * t8a g κ l μ y := by
  rw [(eq785a U g hU hC2 hs hdet y hy l μ).1]
  have hk : κ * t8a g κ l μ y = rhs20b g l μ y := by
    rw [t8a]
    field_simp
  have hS : ∑ α, ∑ β, ∑ ν, (g y)⁻¹ ν β * Γ g ν μ α y * Γ g β α l y
      = ∑ ρ, ∑ ν, ∑ α, (g y)⁻¹ ρ ν * Γ g ρ μ α y * Γ g ν α l y := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hk, rhs20b, F785, GG, hS]
  ring

end Field2

/-! ## Along a C³ field -/

section Field3

set_option linter.unusedSectionVars false

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
  (hU : IsOpen U) (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U)
  (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0)
include hU hC3 hs hdet

theorem inv_C3 {y : Pt} (hy : y ∈ U) (a b : Fin 4) : ContDiffAt ℝ 3 (fun z => (g z)⁻¹ a b) y :=
  contDiffAt_inv (fun i j => (hC3 i j).contDiffAt (hU.mem_nhds hy)) (hdet y hy) a b

theorem Γ_C2 {y : Pt} (hy : y ∈ U) (a b c : Fin 4) : ContDiffAt ℝ 2 (Γ g a b c) y := by
  have hp : ∀ i j k, ContDiffAt ℝ 2 (pd (fun z => g z i j) k) y :=
    fun i j k => contDiffAt_pd ((hC3 i j).contDiffAt (hU.mem_nhds hy)) (by norm_num) k
  have hbr : ∀ m n e, ContDiffAt ℝ 2 (br g m n e) y := fun m n e => by
    show ContDiffAt ℝ 2 (fun x => 1 / 2 * (pd (fun y => g y m e) n x + pd (fun y => g y n e) m x
      - pd (fun y => g y m n) e x)) y
    exact contDiffAt_const.mul (((hp m e n).add (hp n e m)).sub (hp m n e))
  show ContDiffAt ℝ 2 (fun x => -∑ α, (g x)⁻¹ c α * br g a b α x) y
  exact (ContDiffAt.sum fun α _ => ((inv_C3 hU hC3 hs hdet hy c α).of_le (by norm_num)).mul (hbr a b α)).neg

theorem L16a_d {y : Pt} (hy : y ∈ U) (μ ν : Fin 4) : DifferentiableAt ℝ (L16a g μ ν) y := by
  have hΓ := fun a b c => (Γ_C2 hU hC3 hs hdet hy a b c).differentiableAt two_ne_zero
  show DifferentiableAt ℝ (fun x => ∑ α, pd (Γ g μ ν α) α x + ∑ α, ∑ β, Γ g μ β α x * Γ g ν α β x) y
  exact (DifferentiableAt.fun_sum fun α _ => differentiableAt_pd (Γ_C2 hU hC3 hs hdet hy μ ν α) α).fun_add
    (DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ => (hΓ μ β α).fun_mul (hΓ ν α β))

/-- The T_im that (6) assigns is differentiable. -/
theorem T6_d {y : Pt} (hy : y ∈ U) (κ : ℝ) (a b : Fin 4) : DifferentiableAt ℝ (T6 g κ a b) y := by
  have hG : DifferentiableAt ℝ (fun z => g z a b) y :=
    ((hC3 a b).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hsc : DifferentiableAt ℝ (scal g (L16a g)) y := by
    show DifferentiableAt ℝ (fun x => ∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * L16a g ρ σ x) y
    exact DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
      ((inv_C3 hU hC3 hs hdet hy ρ σ).differentiableAt (by norm_num)).fun_mul (L16a_d hU hC3 hs hdet hy ρ σ)
  have h := (((differentiableAt_const (1 / 2 : ℝ)).fun_mul hG).fun_mul hsc).fun_sub (L16a_d hU hC3 hs hdet hy a b)
  have e : T6 g κ a b = fun z => κ⁻¹ * (1 / 2 * g z a b * scal g (L16a g) z - L16a g a b z) :=
    funext fun z => div_eq_inv_mul _ _
  rw [e]
  exact h.const_mul κ⁻¹

/-- The double divergence of (22) of 4 November (the step of leg 3's proof of `eq22`): ∂/∂x_μ of the
bracket of (22) is 2 Σ_λ ∂F^λ_μ/∂x_λ. -/
theorem lhs22_div {x : Pt} (hx : x ∈ U) (μ : Fin 4) :
    pd (lhs22 g) μ x = 2 * ∑ l, pd (F785 g l μ) l x := by
  have hC2 := C2_of_C3 hU hC3 hs hdet
  have hC1 := C1_of_C2 hU hC2
  have hI3 : ∀ y ∈ U, ∀ a b, ContDiffAt ℝ 3 (fun z => (g z)⁻¹ a b) y :=
    fun y hy a b => inv_C3 hU hC3 hs hdet hy a b
  have hΓ2 : ∀ y ∈ U, ∀ a b c, ContDiffAt ℝ 2 (Γ g a b c) y :=
    fun y hy a b c => Γ_C2 hU hC3 hs hdet hy a b c
  -- W l ν α = g^{νλ} Γ^α_μν, the terms of the first sum of both p. 785 displays
  set W : Fin 4 → Fin 4 → Fin 4 → Pt → ℝ := fun l ν α y => (g y)⁻¹ ν l * Γ g μ ν α y with hWdef
  have hW2 : ∀ y ∈ U, ∀ l ν α, ContDiffAt ℝ 2 (W l ν α) y := fun y hy l ν α =>
    ((hI3 y hy ν l).of_le (by norm_num)).mul (hΓ2 y hy μ ν α)
  have hWd : ∀ y ∈ U, ∀ l ν α, DifferentiableAt ℝ (W l ν α) y :=
    fun y hy l ν α => (hW2 y hy l ν α).differentiableAt two_ne_zero
  have hWpd : ∀ y ∈ U, ∀ l ν α c, DifferentiableAt ℝ (pd (W l ν α) c) y :=
    fun y hy l ν α c => differentiableAt_pd (hW2 y hy l ν α) c
  have hL'd : DifferentiableAt ℝ (GG g) x :=
    DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun τ _ =>
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((inv_d hU hC2 hdet hx σ τ).fun_mul (Γ_d hU hC2 hdet hx σ β α)).fun_mul (Γ_d hU hC2 hdet hx τ α β)
  have hL' : GG g =ᶠ[𝓝 x] Lag g := by
    filter_upwards [hU.mem_nhds hx] with y hy using (Lag_jet hU hC1 hs hdet hy).symm
  have hdivd : ∀ l, DifferentiableAt ℝ (fun y => div785 g l μ y) x := fun l =>
    DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun ν _ => hWpd x hx l ν α α
  have hsumF : ∑ l, pd (F785 g l μ) l x = ∑ l, ∑ α, ∑ ν, pd2 (W l ν α) α l x - 1 / 2 * pd (Lag g) μ x := by
    have hpdF : ∀ l, pd (F785 g l μ) l x
        = ∑ α, ∑ ν, pd2 (W l ν α) α l x - 1 / 2 * (if l = μ then 1 else 0) * pd (Lag g) l x := by
      intro l
      show pd (fun y => div785 g l μ y - 1 / 2 * (if l = μ then 1 else 0) * GG g y) l x = _
      rw [pd_sub (hdivd l) (hL'd.const_mul _), pd_const_mul hL'd, pd_eq_of_eventuallyEq hL' l]
      congr 1
      exact pd_sum2 (fun α ν => hWpd x hx l ν α α) l
    simp only [hpdF, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- Σ_λα ∂_λ ∂_α (g^{νλ} Γ^α_μν), symmetrized by the compatibility relation
  have hYat : ∀ y ∈ U, ∀ l α, (fun z => gd g μ z l α) =ᶠ[𝓝 y] fun z => ∑ ν, (W l ν α z + W α ν l z) := by
    intro y hy l α
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [compat_field hU hC1 hs hdet hz μ l α]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [hWdef]
    rw [inv_symm (hs z hz) l ν]
    ring
  have hpd2Y : ∀ l α, pd2 (fun y => gd g μ y l α) α l x
      = ∑ ν, (pd2 (W l ν α) α l x + pd2 (W α ν l) α l x) := by
    intro l α
    have h1 : pd (fun y => gd g μ y l α) α =ᶠ[𝓝 x]
        fun y => ∑ ν, (pd (W l ν α) α y + pd (W α ν l) α y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [pd_eq_of_eventuallyEq (hYat y hy l α), pd_sum (fun ν => (hWd y hy l ν α).fun_add (hWd y hy α ν l))]
      exact Finset.sum_congr rfl fun ν _ => pd_add (hWd y hy l ν α) (hWd y hy α ν l) α
    show pd (pd (fun y => gd g μ y l α) α) l x = _
    rw [pd_eq_of_eventuallyEq h1, pd_sum (fun ν => (hWpd x hx l ν α α).fun_add (hWpd x hx α ν l α))]
    exact Finset.sum_congr rfl fun ν _ => pd_add (hWpd x hx l ν α α) (hWpd x hx α ν l α) l
  have hsym : ∑ l, ∑ α, ∑ ν, pd2 (W α ν l) α l x = ∑ l, ∑ α, ∑ ν, pd2 (W l ν α) α l x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
      fun ν _ => pd2_comm (hW2 x hx a ν b) a b
  -- ∂/∂x_μ of the bracket of (22)
  have hlhs : pd (lhs22 g) μ x
      = ∑ a, ∑ b, pd (pd (pd (fun z => (g z)⁻¹ a b) a) b) μ x - pd (Lag g) μ x := by
    have hp2d : ∀ a b, DifferentiableAt ℝ (pd2 (fun z => (g z)⁻¹ a b) a b) x := fun a b =>
      (contDiffAt_pd (m := 1) (contDiffAt_pd (m := 2) (hI3 x hx a b) (by norm_num) a) (by norm_num) b).differentiableAt
        one_ne_zero
    show pd (fun y => ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) α β y - Lag g y) μ x = _
    rw [pd_sub (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => hp2d a b)
      (Lag_d hU hC2 hs hdet hx), pd_sum2 hp2d]
    rfl
  have h3 : ∀ a b, pd (pd (pd (fun z => (g z)⁻¹ a b) a) b) μ x = pd2 (fun y => gd g μ y a b) b a x :=
    fun a b => by rw [pd3_swap hU hx (fun y hy => hI3 y hy a b) a b μ]; rfl
  rw [hlhs, hsumF]
  simp only [h3, hpd2Y, Finset.sum_add_distrib, hsym]
  ring

theorem F785_d {x : Pt} (hx : x ∈ U) (l μ : Fin 4) : DifferentiableAt ℝ (F785 g l μ) x := by
  have hC2 := C2_of_C3 hU hC3 hs hdet
  have hW2 : ∀ ν α, ContDiffAt ℝ 2 (fun y => (g y)⁻¹ ν l * Γ g μ ν α y) x := fun ν α =>
    ((inv_C3 hU hC3 hs hdet hx ν l).of_le (by norm_num)).mul (Γ_C2 hU hC3 hs hdet hx μ ν α)
  have hdivd : DifferentiableAt ℝ (fun y => div785 g l μ y) x :=
    DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun ν _ => differentiableAt_pd (hW2 ν α) α
  have hL'd : DifferentiableAt ℝ (GG g) x :=
    DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun τ _ =>
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((inv_d hU hC2 hdet hx σ τ).fun_mul (Γ_d hU hC2 hdet hx σ β α)).fun_mul (Γ_d hU hC2 hdet hx τ α β)
  exact hdivd.fun_sub (hL'd.const_mul _)

end Field3

/-! ## The statements -/

theorem eq8a : Eq8a := by
  intro U g hU hC1 hs hdet κ hκ x hx
  have h20 := fun l σ => (eq20b U g hU hC1 hs hdet κ hκ x hx l σ).1
  refine ⟨fun l σ => ?_, ?_⟩
  · rw [t8a, ← h20 l σ]
    field_simp
  · have hk : κ * t8b g κ x = ∑ σ, rhs20b g σ σ x := by
      simp only [t8b, t8a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by field_simp
    rw [hk, Lag_jet hU hC1 hs hdet hx]
    exact trace8a (fun a b => (g x)⁻¹ a b) (fun a b c => Γ g a b c x)

theorem eq5_8b : Eq5_8b := by
  intro g x hs hd
  have hH := inv_symm hs
  refine ⟨fun T => ?_, fun κ => ⟨?_, fun l σ => ?_⟩⟩
  · simp only [scal, Tmix]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hH a b]
  · simp only [scal, tlow, t8b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    have e : ∀ k, ∑ σ, (g x)⁻¹ ρ σ * (g x σ k * t8a g κ k ρ x) = (if ρ = k then 1 else 0) * t8a g κ k ρ x :=
      fun k => by
        rw [← inv_mul_apply hd ρ k, Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ _ => by ring
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [Tmix, tlow, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ k, ∑ ν, (g x)⁻¹ ν l * (g x ν k * t8a g κ k σ x) = (if l = k then 1 else 0) * t8a g κ k σ x :=
      fun k => by
        rw [← inv_mul_apply hd l k, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ν _ => by rw [hH ν l]; ring
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem eq8 : Eq8 := by
  intro U g hU hC2 hs h1 κ hκ x hx σ
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => by rw [h1 y hy]; norm_num
  have hneg : ∀ y ∈ U, (g y).det < 0 := fun y hy => by rw [h1 y hy]; norm_num
  have hid := sum_dgL hU hC2 hs hdet hx hκ σ
  refine ⟨hid, fun T hT hfe => ?_⟩
  have hTm : ∀ l, DifferentiableAt ℝ (Tmix g T l σ) x := fun l =>
    DifferentiableAt.fun_sum fun ν _ => (inv_d hU hC2 hdet hx ν l).fun_mul (hT σ ν)
  have ht := fun l => t8a_d hU hC2 hs hdet hx hκ l σ
  -- the relation before (8): Σ g_im ∂g^{im}/∂x_σ = 0 where √−g = 1
  have h0 : ∑ i, ∑ m, g x i m * gd g σ x i m = 0 := by
    have e := (eq845 U g hU (C1_of_C2 hU hC2) hs hneg x hx σ).1
    rw [pd_lgs_zero hU h1 hx σ, neg_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  -- (6) at x, multiplied by ∂g^{im}/∂x_σ and summed
  have hfe' : ∑ i, ∑ m, gd g σ x i m * L16a g i m x = -κ * ∑ i, ∑ m, gd g σ x i m * T i m x := by
    have e : ∀ i m, gd g σ x i m * L16a g i m x
        = -κ * (gd g σ x i m * T i m x) + 1 / 2 * κ * scal g T x * (g x i m * gd g σ x i m) :=
      fun i m => by rw [hfe]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero]
  have hdiv : ∑ l, pd (t8a g κ l σ) l x = 1 / 2 * ∑ μ, ∑ ν, gd g σ x μ ν * T μ ν x := by
    have h := hid.symm.trans hfe'
    have h2 : κ * (2 * ∑ l, pd (t8a g κ l σ) l x - ∑ μ, ∑ ν, gd g σ x μ ν * T μ ν x) = 0 := by
      linear_combination -h
    have h3 := (mul_eq_zero.mp h2).resolve_left hκ
    linarith
  have hsum : ∑ l, pd (fun y => Tmix g T l σ y + t8a g κ l σ y) l x
      = ∑ l, pd (Tmix g T l σ) l x + ∑ l, pd (t8a g κ l σ) l x := by
    simp only [fun l => pd_add (hTm l) (ht l) l, Finset.sum_add_distrib]
  show _ ↔ ∑ l, pd (Tmix g T l σ) l x = -(1 / 2) * ∑ μ, ∑ ν, gd g σ x μ ν * T μ ν x
  rw [hsum, hdiv]
  constructor <;> intro h <;> linarith

theorem eq9 : Eq9 := by
  intro U g hU hC2 hs h1 κ hκ x hx
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => by rw [h1 y hy]; norm_num
  have hneg : ∀ y ∈ U, (g y).det < 0 := fun y hy => by rw [h1 y hy]; norm_num
  have h21 := (eq21 U g hU hC2 hs hneg x hx).1
  have h21a : lhs21a g x = 0 := by
    simp only [lhs21a]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rw [pd_eq_of_eventuallyEq (h := fun _ => (0 : ℝ)) (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [pd_lgs_zero hU h1 hy β, mul_zero]) α, pd_const]
  have hL := (eq8a U g hU (C1_of_C2 hU hC2) hs hdet κ hκ x hx).2
  have hid : ∑ i, ∑ m, (g x)⁻¹ i m * L16a g i m x
      = ∑ α, ∑ β, pd2 (fun y => (g y)⁻¹ α β) α β x - κ * t8b g κ x := by
    rw [h21, h21a, add_zero, lhs22, hL]
  refine ⟨hid, fun T hfe => ?_⟩
  have htr := trace_inv (hdet x hx) (hs x hx)
  have e : ∑ i, ∑ m, (g x)⁻¹ i m * L16a g i m x = κ * scal g T x := by
    have e1 : ∀ i m, (g x)⁻¹ i m * L16a g i m x
        = -κ * ((g x)⁻¹ i m * T i m x) + 1 / 2 * κ * scal g T x * ((g x)⁻¹ i m * g x i m) :=
      fun i m => by rw [hfe]; ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, htr]
    simp only [scal]
    ring
  simp only [br9]
  linarith

theorem eq9_21 : Eq9_21 := by
  intro U g hU hC2 hs hneg κ T hκ x hx hfe
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hneg y hy).ne
  have h := (eq21 U g hU hC2 hs hneg x hx).2 κ T hfe
  have hL := (eq8a U g hU (C1_of_C2 hU hC2) hs hdet κ hκ x hx).2
  have h5 := (eq5_8b g x (hs x hx) (hdet x hx)).1 T
  rw [lhs22, ← hL, ← h5] at h
  linear_combination h

theorem eq10 : Eq10 := by
  intro U g hU hC3 hs hdet κ hκ x hx μ
  have hC2 := C2_of_C3 hU hC3 hs hdet
  have hC1 := C1_of_C2 hU hC2
  have hFd := fun l => F785_d hU hC3 hs hdet hx l μ
  have ht : ∀ l σ, DifferentiableAt ℝ (t8a g κ l σ) x := fun l σ => t8a_d hU hC2 hs hdet hx hκ l σ
  have hA : ∑ l, pd (fun y => ∑ ν, (g y)⁻¹ ν l * L16a g μ ν y) l x
      = ∑ l, pd (F785 g l μ) l x + κ * ∑ l, pd (t8a g κ l μ) l x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pd_eq_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds hx] with y hy using contr_L16a hU hC2 hs hdet hy hκ l μ) l,
      pd_add (hFd l) ((ht l μ).const_mul κ), pd_const_mul (ht l μ)]
  have hC : pd (lhs22 g) μ x
      = pd (fun y => ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) α β y - κ * t8b g κ y) μ x :=
    pd_eq_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [lhs22, (eq8a U g hU hC1 hs hdet κ hκ y hy).2]) μ
  have hid : ∑ l, pd (fun y => ∑ ν, (g y)⁻¹ ν l * L16a g μ ν y) l x
      = 1 / 2 * pd (fun y => ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) α β y - κ * t8b g κ y) μ x
        + κ * ∑ l, pd (t8a g κ l μ) l x := by
    rw [hA, ← hC, lhs22_div hU hC3 hs hdet hx μ]
    ring
  refine ⟨hid, fun T hT hfe => ?_⟩
  have hTm : ∀ l, DifferentiableAt ℝ (Tmix g T l μ) x := fun l =>
    DifferentiableAt.fun_sum fun ν _ => (inv_d hU hC2 hdet hx ν l).fun_mul (hT μ ν)
  have hsc : DifferentiableAt ℝ (scal g T) x :=
    DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
      (inv_d hU hC2 hdet hx ρ σ).fun_mul (hT ρ σ)
  -- (6) on U, multiplied by g^{νλ} and summed over ν
  have hev6 : ∀ l, (fun y => ∑ ν, (g y)⁻¹ ν l * L16a g μ ν y) =ᶠ[𝓝 x]
      fun y => -κ * Tmix g T l μ y + 1 / 2 * κ * (if μ = l then 1 else 0) * scal g T y := by
    intro l
    filter_upwards [hU.mem_nhds hx] with y hy
    have hmi := mul_inv_apply (g := g) (x := y) (hdet y hy) μ l
    have e : ∀ ν, (g y)⁻¹ ν l * L16a g μ ν y
        = -κ * ((g y)⁻¹ ν l * T μ ν y) + 1 / 2 * κ * scal g T y * (g y μ ν * (g y)⁻¹ ν l) :=
      fun ν => by rw [hfe y hy]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hmi, Tmix]
    ring
  have hL : ∑ l, pd (fun y => ∑ ν, (g y)⁻¹ ν l * L16a g μ ν y) l x
      = -κ * ∑ l, pd (Tmix g T l μ) l x + 1 / 2 * κ * pd (scal g T) μ x := by
    have e : ∀ l, pd (fun y => ∑ ν, (g y)⁻¹ ν l * L16a g μ ν y) l x
        = -κ * pd (Tmix g T l μ) l x + (if μ = l then 1 / 2 * κ * pd (scal g T) l x else 0) := by
      intro l
      rw [pd_eq_of_eventuallyEq (hev6 l), pd_add ((hTm l).const_mul _) (hsc.const_mul _),
        pd_const_mul (hTm l), pd_const_mul hsc]
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hD : DifferentiableAt ℝ (fun y => ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) α β y - κ * t8b g κ y) x := by
    have hp2d : ∀ a b, DifferentiableAt ℝ (pd2 (fun z => (g z)⁻¹ a b) a b) x := fun a b =>
      (contDiffAt_pd (m := 1) (contDiffAt_pd (m := 2) (inv_C3 hU hC3 hs hdet hx a b) (by norm_num) a)
        (by norm_num) b).differentiableAt one_ne_zero
    have htb : DifferentiableAt ℝ (t8b g κ) x := DifferentiableAt.fun_sum fun σ _ => ht σ σ
    exact (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => hp2d a b).fun_sub
      (htb.const_mul κ)
  have hbr : pd (br9 g κ T) μ x
      = pd (fun y => ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) α β y - κ * t8b g κ y) μ x
        - κ * pd (scal g T) μ x := by
    have e : br9 g κ T
        = fun y => (∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) α β y - κ * t8b g κ y) - κ * scal g T y :=
      funext fun y => by simp only [br9]; ring
    rw [e, pd_sub hD (hsc.const_mul κ), pd_const_mul hsc]
  have hsum : ∑ l, pd (fun y => Tmix g T l μ y + t8a g κ l μ y) l x
      = ∑ l, pd (Tmix g T l μ) l x + ∑ l, pd (t8a g κ l μ) l x := by
    simp only [fun l => pd_add (hTm l) (ht l μ) l, Finset.sum_add_distrib]
  have key : pd (br9 g κ T) μ x = -(2 * κ) * ∑ l, pd (fun y => Tmix g T l μ y + t8a g κ l μ y) l x := by
    rw [hsum]
    linear_combination hbr - 2 * hid + 2 * hL
  have h2κ : -(2 * κ) ≠ 0 := by
    intro h
    exact hκ (by linarith)
  rw [key]
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    exact (mul_eq_zero.mp h).resolve_left h2κ

theorem eq10_9 : Eq10_9 := by
  intro U g κ T hU h9 x hx μ
  rw [pd_eq_of_eventuallyEq (h := fun _ => (0 : ℝ))
    (by filter_upwards [hU.mem_nhds hx] with y hy using h9 y hy) μ, pd_const]

theorem noOtherAssumption : NoOtherAssumption := by
  intro U g hU hC3 hs h1 κ T hκ hfe x hx
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => by rw [h1 y hy]; norm_num
  have hC2 := C2_of_C3 hU hC3 hs hdet
  -- (6) on U makes T the T_im that (6) assigns, so T is differentiable at x
  have hTU : ∀ y ∈ U, ∀ a b, T a b y = T6 g κ a b y := fun y hy a b =>
    (eq6_T U g hU hs hdet κ hκ y hy).2 T (hfe y hy) a b
  have hT : ∀ a b, DifferentiableAt ℝ (T a b) x := fun a b =>
    (T6_d hU hC3 hs hdet hx κ a b).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hx] with y hy using hTU y hy a b)
  have h9 : ∀ y ∈ U, br9 g κ T y = 0 := fun y hy => (eq9 U g hU hC2 hs h1 κ hκ y hy).2 T (hfe y hy)
  have h10 := eq10_9 U g κ T hU h9 x hx
  have h8 : ∀ σ, ∑ l, pd (fun y => Tmix g T l σ y + t8a g κ l σ y) l x = 0 := fun σ =>
    ((eq10 U g hU hC3 hs hdet κ hκ x hx σ).2 T hT hfe).mpr (h10 σ)
  exact ⟨fun σ => ((eq8 U g hU hC2 hs h1 κ hκ x hx σ).2 T hT (hfe x hx)).mp (h8 σ), h8, h9 x hx, h10⟩

/-- The sentence after (10) as printed, with (7) as its premise: where √−g = 1 on U, if (6) and (7) hold on U, then (8),
(9) and (10) hold there, by the directions the paper takes: (7) ⟹ (8) (`Eq8`) and (8) ⟹ (10) (`Eq10`), with (10) the
derivative of (9) (`Eq10_9`). `NoOtherAssumption` drops that premise. -/
theorem noOtherAssumption_printed (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (hU : IsOpen U)
    (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (h1 : ∀ y ∈ U, (g y).det = -1) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (hκ : κ ≠ 0)
    (hfe : ∀ y ∈ U, ∀ i m, L16a g i m y = -κ * (T i m y - 1 / 2 * g y i m * scal g T y))
    (h7 : ∀ y ∈ U, ∀ σ : Fin 4, ∑ l, pd (Tmix g T l σ) l y
      = -(1 / 2) * ∑ μ, ∑ ν, pd (fun z => (g z)⁻¹ μ ν) σ y * T μ ν y)
    (x : Pt) (hx : x ∈ U) :
    (∀ σ : Fin 4, ∑ l, pd (fun y => Tmix g T l σ y + t8a g κ l σ y) l x = 0)
      ∧ br9 g κ T x = 0
      ∧ ∀ μ : Fin 4, pd (br9 g κ T) μ x = 0 := by
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => by rw [h1 y hy]; norm_num
  have hC2 := C2_of_C3 hU hC3 hs hdet
  have hT : ∀ a b, DifferentiableAt ℝ (T a b) x := fun a b =>
    (T6_d hU hC3 hs hdet hx κ a b).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hx] with y hy using
        (eq6_T U g hU hs hdet κ hκ y hy).2 T (hfe y hy) a b)
  have h8 : ∀ σ, ∑ l, pd (fun y => Tmix g T l σ y + t8a g κ l σ y) l x = 0 := fun σ =>
    ((eq8 U g hU hC2 hs h1 κ hκ x hx σ).2 T hT (hfe x hx)).mpr (h7 x hx σ)
  exact ⟨h8, (eq9 U g hU hC2 hs h1 κ hκ x hx).2 T (hfe x hx),
    fun μ => ((eq10 U g hU hC3 hs hdet κ hκ x hx μ).2 T hT hfe).mp (h8 μ)⟩

end Einstein1915.Nov25
