import EinsteinFormal.Nov1915.Proofs80f
import EinsteinFormal.Nov1915.Alg80g
import EinsteinFormal.Nov1915.Statements80g

/-!
# Proofs: coordinates with √−g constant to the second order and Σ_β ∂g^{αβ}/∂x_β = 0 at a point, leg 80g

Proves `CoordHarmonicPoint` of `EinsteinFormal.Nov1915.Statements80g`. In coordinates with g_μν = diag(−1, −1, −1, 1) and vanishing
first derivatives at the point (leg 51f, `exists_normal`), a substitution of the third degree (leg 80f, `gpull_cub_jet`) is
followed by one of the second degree (`gpull_qd_jet`), which gives the g_μν the first derivatives B_{i,mc} + B_{m,ic}. At a
point with g_μν = diag(−1, −1, −1, 1) the derivatives of lg √−g and of Σ_μν g^{μν} Γ^α_μν are written in the first and second
derivatives of the g_μν (`lgs_eta`, `con_eta`), and the coefficients of the two substitutions are those of `quad_cubic_exists`.
-/

set_option autoImplicit false

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11 Filter Topology Matrix Finset
open scoped ContDiff
open Einstein1916.Hamilton (Fld Lor sg sg_sq H2 H2_sy Tf Gsc gsc_at gsc_eq gsc_gpull exists_normal gpull_fld inv_eta
  cub cub_cd pd_quad flat_fld)
open Einstein1916.Grundlage (flatMetric)

/-! ## The substitution of the second degree -/

/-- The linear forms of the substitution of the second degree. -/
noncomputable def Lq (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (a c : Fin 4) (z : Pt) : ℝ := ∑ l, B a c l * z l

/-- `x_a = z_a + ½ ε_a Σ B_{a,jk} z_j z_k`. -/
noncomputable def qd (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (z : Pt) : Pt := fun a =>
  z a + sg a * (0 + 1 / 2 * ∑ k, ∑ l, B a k l * (z k * z l))

theorem Lq_cd (B : Fin 4 → Fin 4 → Fin 4 → ℝ) {n : WithTop ℕ∞} (a c : Fin 4) : ContDiff ℝ n (Lq B a c) := by
  unfold Lq; fun_prop

theorem Lq_d (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (a c : Fin 4) (z : Pt) : DifferentiableAt ℝ (Lq B a c) z :=
  (Lq_cd (n := 1) B a c).differentiable one_ne_zero z

theorem qd_cd (B : Fin 4 → Fin 4 → Fin 4 → ℝ) {n : WithTop ℕ∞} (a : Fin 4) : ContDiff ℝ n fun z => qd B z a := by
  unfold qd; fun_prop

theorem pd_Lq (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (a c d : Fin 4) (z : Pt) : pd (Lq B a c) d z = B a c d := by
  unfold Lq
  rw [pd_sum fun i => by fun_prop]
  have : ∀ l, pd (fun x : Pt => B a c l * x l) d z = B a c l * if l = d then 1 else 0 := fun l => by
    rw [pd_const_mul (by fun_prop), Einstein1915.Nov18.pd_coord]
  simp [this]

variable {B : Fin 4 → Fin 4 → Fin 4 → ℝ} (hB : ∀ a b c, B a b c = B a c b)

include hB in
theorem jac_qd (z : Pt) (a c : Fin 4) : jac (qd B) z a c = (if a = c then 1 else 0) + sg a * Lq B a c z := by
  show pd (fun z => qd B z a) c z = _
  unfold qd
  rw [pd_add (by fun_prop) (by fun_prop), Einstein1915.Nov18.pd_coord, pd_const_mul (by fun_prop), pd_quad _ (hB a) 0 c z]
  rfl

/-- diag(−1, −1, −1, 1) in new coordinates with ∂x_a/∂x'_c = δ_ac + ε_a P_ac. -/
theorem gpull_flat_jac {φ : Pt → Pt} {P : Fin 4 → Fin 4 → Pt → ℝ}
    (hj : ∀ z a c, jac φ z a c = (if a = c then 1 else 0) + sg a * P a c z) (z : Pt) (i m : Fin 4) :
    gpull flatMetric φ z i m = diagonal sg i m + (P i m z + P m i z) + ∑ a, sg a * (P a i z * P a m z) := by
  have h : gpull flatMetric φ z i m = ∑ a, sg a * (jac φ z a i * jac φ z a m) := by
    rw [gpull_apply]
    refine sum_congr rfl fun b _ => ?_
    have : ∑ a, jac φ z a i * flatMetric (φ z) a b = jac φ z b i * sg b := by
      show ∑ a, jac φ z a i * diagonal sg a b = _
      simp [diagonal_apply]
    rw [this]; ring
  have t : ∀ a, sg a * (jac φ z a i * jac φ z a m) = (if a = i then (if a = m then sg a else 0) else 0)
      + (if a = i then P a m z else 0) + (if a = m then P a i z else 0) + sg a * (P a i z * P a m z) := fun a => by
    rw [hj, hj]
    have q := sg_sq a
    have w1 : (if a = i then (if a = m then sg a else 0) else 0) = (if a = i then 1 else 0) * (if a = m then 1 else 0) * sg a := by
      split_ifs <;> simp
    have w2 : (if a = i then P a m z else 0) = (if a = i then 1 else 0) * P a m z := by split_ifs <;> simp
    have w3 : (if a = m then P a i z else 0) = (if a = m then 1 else 0) * P a i z := by split_ifs <;> simp
    rw [w1, w2, w3]
    linear_combination ((if a = i then 1 else 0) * P a m z + (if a = m then 1 else 0) * P a i z
      + sg a * P a i z * P a m z) * q
  rw [h, sum_congr rfl fun a _ => t a]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [diagonal_apply]; ring

include hB in
/-- diag(−1, −1, −1, 1) after the substitution of the second degree: the first and second derivatives at 0. -/
theorem qd_jet : (∀ i m c, pd (fun z => gpull flatMetric (qd B) z i m) c 0 = qD B i m c) ∧
    ∀ i j k l, H2 (gpull flatMetric (qd B)) 0 i j k l = ∑ a, sg a * (B a i k * B a j l + B a i l * B a j k) := by
  have L0 : ∀ a c, Lq B a c 0 = 0 := fun a c => by simp [Lq]
  have hT : ∀ i m a (z : Pt), DifferentiableAt ℝ (fun z => sg a * (Lq B a i z * Lq B a m z)) z := fun i m a z =>
    ((Lq_d B a i z).fun_mul (Lq_d B a m z)).const_mul _
  have hp : ∀ i m c, pd (fun z => gpull flatMetric (qd B) z i m) c = fun z => (B i m c + B m i c)
      + ∑ a, sg a * (Lq B a i z * B a m c + Lq B a m z * B a i c) := fun i m c => by
    funext z
    simp only [gpull_flat_jac (jac_qd hB)]
    rw [pd_add ((differentiableAt_const _).fun_add ((Lq_d B i m z).fun_add (Lq_d B m i z)))
        (DifferentiableAt.fun_sum fun a _ => hT i m a z),
      pd_add (differentiableAt_const _) ((Lq_d B i m z).fun_add (Lq_d B m i z)), pd_const,
      pd_add (Lq_d B i m z) (Lq_d B m i z), pd_Lq, pd_Lq, pd_sum fun a => hT i m a z, zero_add]
    congr 1
    exact sum_congr rfl fun a _ => by
      rw [pd_const_mul ((Lq_d B a i z).fun_mul (Lq_d B a m z)), pd_mul (Lq_d B a i z) (Lq_d B a m z), pd_Lq, pd_Lq]
  refine ⟨fun i m c => by rw [hp]; simp [L0, qD], fun i j k l => ?_⟩
  have hS : ∀ a, DifferentiableAt ℝ (fun z : Pt => sg a * (Lq B a i z * B a j k + Lq B a j z * B a i k)) 0 := fun a =>
    (((Lq_d B a i 0).mul_const _).fun_add ((Lq_d B a j 0).mul_const _)).const_mul _
  show pd (pd (fun z => gpull flatMetric (qd B) z i j) k) l 0 = _
  rw [hp, pd_add (differentiableAt_const _) (DifferentiableAt.fun_sum fun a _ => hS a), pd_const, zero_add, pd_sum hS]
  refine sum_congr rfl fun a _ => ?_
  rw [pd_const_mul (((Lq_d B a i 0).mul_const _).fun_add ((Lq_d B a j 0).mul_const _)),
    pd_add ((Lq_d B a i 0).mul_const _) ((Lq_d B a j 0).mul_const _),
    pd_mul (Lq_d B a i 0) (differentiableAt_const _), pd_mul (Lq_d B a j 0) (differentiableAt_const _), pd_Lq, pd_Lq, pd_const,
    pd_const]
  ring

include hB in
theorem jac_qd_zero : jac (qd B) 0 = 1 := by
  ext a c; rw [jac_qd hB, Matrix.one_apply]; simp [Lq]

include hB in
/-- The g_μν after x = x' + ½ ε B x'x', for g_μν = diag(−1, −1, −1, 1) with vanishing first derivatives at 0: the values stay,
the first derivatives become B_{i,mc} + B_{m,ic}, the second derivatives H_{ij,kl} + Σ_a ε_a (B_{a,ik} B_{a,jl} + B_{a,il} B_{a,jk}). -/
theorem gpull_qd_jet {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 2 g U) (h0U : (0 : Pt) ∈ U)
    (hη : g 0 = diagonal sg) (h0 : ∀ i j c, pd (fun z => g z i j) c 0 = 0) :
    gpull g (qd B) 0 = diagonal sg ∧ (∀ i m c, pd (fun z => gpull g (qd B) z i m) c 0 = qD B i m c) ∧
    ∀ i j k l, H2 (gpull g (qd B)) 0 i j k l = H2 g 0 i j k l + ∑ a, sg a * (B a i k * B a j l + B a i l * B a j k) := by
  have hj := jac_qd_zero hB
  have c0 : qd B 0 = 0 := by funext a; simp [qd]
  have hq : ContDiff ℝ 2 (qd B) := contDiff_pi.2 fun a => qd_cd B a
  have fj := qd_jet hB
  have hκ : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b - diagonal sg a b) (qd B 0) := fun a b => by
    rw [c0]; exact ((hg.2.1 a b).contDiffAt (hg.1.mem_nhds h0U)).sub contDiffAt_const
  have κ1 : ∀ a b c, pd (fun w => g w a b - diagonal sg a b) c (qd B 0) = 0 := fun a b c => by
    rw [c0, pd_sub (((hg.2.1 a b).contDiffAt (hg.1.mem_nhds h0U)).differentiableAt two_ne_zero)
      (differentiableAt_const _), h0, pd_const, sub_zero]
  have κ2 : ∀ a b c d, pd2 (fun w => g w a b - diagonal sg a b) c d (qd B 0) = H2 g 0 a b c d := fun a b c d => by
    rw [c0]
    have e' : pd (fun w => g w a b - diagonal sg a b) c =ᶠ[𝓝 0] pd (fun w => g w a b) c := by
      filter_upwards [((hg.2.1 a b).contDiffAt (hg.1.mem_nhds h0U)).eventually (by simp)] with w hw
      rw [pd_sub (hw.differentiableAt (by norm_num)) (differentiableAt_const _), pd_const, sub_zero]
    rw [pd2, pd_eq_of_eventuallyEq e' d]; rfl
  have uj := fun a b => jet_comp_id (hκ a b) hq.contDiffAt (κ1 a b) hj
  have hu : ∀ a b, ContDiffAt ℝ 2 (fun z => g (qd B z) a b - diagonal sg a b) 0 := fun a b =>
    (hκ a b).comp (0 : Pt) hq.contDiffAt
  have u0 : ∀ a b, g (qd B 0) a b - diagonal sg a b = 0 := fun a b => by rw [c0, hη, sub_self]
  have hJ : ∀ a i, ContDiff ℝ 2 fun z => jac (qd B) z a i := fun a i => by
    have : (fun z => jac (qd B) z a i) = fun z => (if a = i then 1 else 0) + sg a * Lq B a i z :=
      funext fun z => jac_qd hB z a i
    rw [this]; exact contDiff_const.add (contDiff_const.mul (Lq_cd B a i))
  have hf : ∀ a b i m, ContDiffAt ℝ 2 (fun z => jac (qd B) z a i * jac (qd B) z b m) 0 := fun a b i m =>
    ((hJ a i).mul (hJ b m)).contDiffAt
  have pj := fun a b i m => pd2_mul_flat (hf a b i m) (hu a b) (u0 a b) (uj a b).1
  have hterm : ∀ a b i m, ContDiffAt ℝ 2
      (fun z => jac (qd B) z a i * jac (qd B) z b m * (g (qd B z) a b - diagonal sg a b)) 0 := fun a b i m =>
    (hf a b i m).mul (hu a b)
  have hsum : ∀ i m, ContDiffAt ℝ 2
      (fun z => ∑ a, ∑ b, jac (qd B) z a i * jac (qd B) z b m * (g (qd B z) a b - diagonal sg a b)) 0 := fun i m =>
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => hterm a b i m
  have hflat : ∀ i m, ContDiffAt ℝ 2 (fun z => gpull flatMetric (qd B) z i m) 0 := fun i m => by
    have : (fun z => gpull flatMetric (qd B) z i m) = fun z => diagonal sg i m + (Lq B i m z + Lq B m i z)
        + ∑ a, sg a * (Lq B a i z * Lq B a m z) := funext fun z => gpull_flat_jac (jac_qd hB) z i m
    rw [this]
    exact ((contDiff_const.add ((Lq_cd B i m).add (Lq_cd B m i))).add
      (ContDiff.sum fun a _ => contDiff_const.mul ((Lq_cd B a i).mul (Lq_cd B a m)))).contDiffAt
  have dec : ∀ i m, (fun z => gpull g (qd B) z i m) = fun z => gpull flatMetric (qd B) z i m
      + ∑ a, ∑ b, jac (qd B) z a i * jac (qd B) z b m * (g (qd B z) a b - diagonal sg a b) := fun i m => by
    funext z
    rw [gpull_apply, gpull_apply]
    exact split_gpull (jac (qd B) z) (g (qd B z)) (diagonal sg) i m
  refine ⟨?_, fun i m c => ?_, fun i j k l => ?_⟩
  · rw [gpull, hj, c0, hη]; simp
  · rw [dec, pd_add ((hflat i m).differentiableAt two_ne_zero) ((hsum i m).differentiableAt two_ne_zero), fj.1,
      pd_sum fun a => (ContDiffAt.sum fun b _ => hterm a b i m).differentiableAt two_ne_zero]
    simp only [pd_sum fun b => (hterm _ b i m).differentiableAt two_ne_zero, (pj _ _ i m).1, sum_const_zero, add_zero]
  · show pd2 (fun z => gpull g (qd B) z i j) k l 0 = _
    rw [dec, pd2_add2 (hflat i j) (hsum i j), pd2_sum4 fun a => ContDiffAt.sum fun b _ => hterm a b i j]
    simp only [pd2_sum4 fun b => hterm _ b i j, (pj _ _ i j).2, (uj _ _).2, κ2, hj, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have := fj.2 i j k l
    simp only [H2] at this
    rw [this]; ring

omit hB

/-! ## Algebra of the formulas at a point with g_μν = diag ε -/

theorem diag_l (X : Fin 4 → ℝ) (a : Fin 4) : ∑ p, diagonal sg a p * X p = sg a * X a := by
  simp [diagonal_apply]

theorem alg_lgs2 (e : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hD : ∀ a b c, D a b c = D b a c) (i m : Fin 4) :
    ∑ l, (e l * (1 / 2 * (N i l l m + N l l i m - N i l l m))
        + ∑ α, 1 / 2 * (D i α l + D l α i - D i l α) * -(e l * e α * D l α m))
      = 1 / 2 * ∑ l, e l * N l l i m - 1 / 2 * ∑ l, ∑ α, e l * e α * D l α i * D l α m := by
  obtain ⟨S, rfl⟩ : ∃ S : Fin 4 → Fin 4 → Fin 4 → ℝ, D = fun a b c => (S a b c + S b a c) / 2 :=
    ⟨D, by funext a b c; rw [hD b a c]; ring⟩
  simp only [Fin.sum_univ_four]; ring

theorem alg_con1 (e : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hD : ∀ a b c, D a b c = D b a c) (hN : ∀ a b c d, N a b c d = N b a c d) (α c : Fin 4) :
    ∑ μ, e μ * -(e α * (1 / 2 * (N μ α μ c + N μ α μ c - N μ μ α c))
          + ∑ ρ, 1 / 2 * (D μ ρ μ + D μ ρ μ - D μ μ ρ) * -(e α * e ρ * D α ρ c))
      + ∑ μ, ∑ ν, -(e α * (1 / 2 * (D μ α ν + D ν α μ - D μ ν α))) * -(e μ * e ν * D μ ν c)
    = -(e α * (∑ j, e j * (N α j j c - N j j α c / 2) - ∑ j, ∑ k, e j * e k * D j k c * (D α j k - D j k α / 2)))
      + e α * ∑ ρ, e ρ * D α ρ c * ∑ μ, e μ * (D ρ μ μ - D μ μ ρ / 2) := by
  obtain ⟨S, rfl⟩ : ∃ S : Fin 4 → Fin 4 → Fin 4 → ℝ, D = fun a b c => (S a b c + S b a c) / 2 :=
    ⟨D, by funext a b c; rw [hD b a c]; ring⟩
  obtain ⟨M, rfl⟩ : ∃ M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, N = fun a b c d => (M a b c d + M b a c d) / 2 :=
    ⟨N, by funext a b c d; rw [hN b a c d]; ring⟩
  simp only [Fin.sum_univ_four]; ring

/-! ## A field with g_μν = diag(−1, −1, −1, 1) at a point -/

/-- The first derivatives ∂g_ab/∂x_c at `y`. -/
noncomputable def D1 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun a b c => pd (fun z => g z a b) c y

section Point

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
  (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hd : ∀ y ∈ U, (g y).det < 0) {y : Pt} (hy : y ∈ U) (hη : g y = diagonal sg)
include hU hC2 hs hd hy hη

omit hs in
theorem eta_jets : (∀ a b c, pd (fun z => (g z)⁻¹ a b) c y = -(sg a * sg b * D1 g y a b c)) ∧
    (∀ μ ν ρ, br g μ ν ρ y = 1 / 2 * (D1 g y μ ρ ν + D1 g y ν ρ μ - D1 g y μ ν ρ)) ∧
    ∀ μ ν ρ c, pd (br g μ ν ρ) c y = 1 / 2 * (H2 g y μ ρ ν c + H2 g y ν ρ μ c - H2 g y μ ν ρ c) := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hG : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y := fun i j => (C2at hU hC2 hy i j).differentiableAt two_ne_zero
  have hi : (g y)⁻¹ = diagonal sg := by rw [hη, inv_eta]
  refine ⟨fun a b c => ?_, fun μ ν ρ => rfl, fun μ ν ρ c => pd_br (fun a b => C2at hU hC2 hy a b) μ ν ρ c⟩
  rw [pd_inv (M := g) hU hy hG hdet, hi]
  simp only [diagonal_apply, D1, ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  ring

/-- The first and second derivatives of lg √−g. -/
theorem lgs_eta : (∀ i, pd (lgs g) i y = 1 / 2 * ∑ l, sg l * D1 g y l l i) ∧
    ∀ i m, pd2 (lgs g) i m y = 1 / 2 * ∑ l, sg l * H2 g y l l i m
      - 1 / 2 * ∑ l, ∑ α, sg l * sg α * D1 g y l α i * D1 g y l α m := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hC := fun a b => C2at hU hC2 hy a b
  have hi : (g y)⁻¹ = diagonal sg := by rw [hη, inv_eta]
  obtain ⟨j1, j2, j3⟩ := eta_jets hU hC2 hd hy hη
  have hD : ∀ a b c, D1 g y a b c = D1 g y b a c := fun a b c => pd_symm hU hs hy a b c
  have hc : ∀ z ∈ U, ∀ i, ∑ l, chr g i l l z = pd (lgs g) i z := fun z hz i => contr_eq hU (C1_of_C2 hU hC2) hs hd hz i
  refine ⟨fun i => ?_, fun i m => ?_⟩
  · rw [← hc y hy i, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    show ∑ α, (g y)⁻¹ l α * br g i l α y = _
    rw [hi, diag_l, j2]; ring
  · have hch : ∀ l, DifferentiableAt ℝ (fun z => chr g i l l z) y := fun l =>
      DifferentiableAt.fun_sum fun α _ => (inv_d hU hC2 hdet hy l α).fun_mul (differentiableAt_br hC i l α)
    have e : pd (lgs g) i =ᶠ[𝓝 y] fun z => ∑ l, chr g i l l z := by
      filter_upwards [hU.mem_nhds hy] with z hz using (hc z hz i).symm
    rw [pd2, pd_eq_of_eventuallyEq e m, pd_sum hch, ← alg_lgs2 sg (D1 g y) (H2 g y) hD i m]
    refine sum_congr rfl fun l _ => ?_
    show pd (fun z => ∑ α, (g z)⁻¹ l α * br g i l α z) m y = _
    rw [pd_sum fun α => (inv_d hU hC2 hdet hy l α).fun_mul (differentiableAt_br hC i l α)]
    simp only [pd_mul (inv_d hU hC2 hdet hy l _) (differentiableAt_br hC i l _), sum_add_distrib, hi, diag_l, j1, j2, j3]

/-- Σ_μν g^{μν} Γ^α_μν and its first derivatives. -/
theorem con_eta (α : Fin 4) :
    ∑ μ, ∑ ν, (g y)⁻¹ μ ν * Γ g μ ν α y = -(sg α * ∑ μ, sg μ * (D1 g y α μ μ - D1 g y μ μ α / 2)) ∧
    ∀ c, pd (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * Γ g μ ν α z) c y =
      -(sg α * (∑ j, sg j * (H2 g y α j j c - H2 g y j j α c / 2)
          - ∑ j, ∑ k, sg j * sg k * D1 g y j k c * (D1 g y α j k - D1 g y j k α / 2)))
        + sg α * ∑ ρ, sg ρ * D1 g y α ρ c * ∑ μ, sg μ * (D1 g y ρ μ μ - D1 g y μ μ ρ / 2) := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hC := fun a b => C2at hU hC2 hy a b
  have hi : (g y)⁻¹ = diagonal sg := by rw [hη, inv_eta]
  obtain ⟨j1, j2, j3⟩ := eta_jets hU hC2 hd hy hη
  have hD : ∀ a b c, D1 g y a b c = D1 g y b a c := fun a b c => pd_symm hU hs hy a b c
  have hN : ∀ a b c d, H2 g y a b c d = H2 g y b a c d := fun a b c d => pd2_symm hU hs hy a b c d
  have hΓ : ∀ μ ν σ, Γ g μ ν σ y = -(sg σ * br g μ ν σ y) := fun μ ν σ => by
    show -∑ α, (g y)⁻¹ σ α * br g μ ν α y = _
    rw [hi, diag_l]
  have hdΓ : ∀ μ ν σ c, pd (Γ g μ ν σ) c y
      = -(sg σ * pd (br g μ ν σ) c y + ∑ ρ, br g μ ν ρ y * pd (fun z => (g z)⁻¹ σ ρ) c y) := fun μ ν σ c => by
    show pd (fun z => -∑ α, (g z)⁻¹ σ α * br g μ ν α z) c y = _
    rw [pd_neg, pd_sum fun α => (inv_d hU hC2 hdet hy σ α).fun_mul (differentiableAt_br hC μ ν α)]
    simp only [pd_mul (inv_d hU hC2 hdet hy σ _) (differentiableAt_br hC μ ν _), sum_add_distrib, hi, diag_l]
  refine ⟨?_, fun c => ?_⟩
  · simp only [hi, diag_l, hΓ, j2]
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun μ _ => by rw [hD μ α μ]; ring
  · rw [pd_sum2 fun μ ν => (inv_d hU hC2 hdet hy μ ν).fun_mul (Γ_d hU hC2 hdet hy μ ν α),
      ← alg_con1 sg (D1 g y) (H2 g y) hD hN α c]
    simp only [pd_mul (inv_d hU hC2 hdet hy _ _) (Γ_d hU hC2 hdet hy _ _ α), sum_add_distrib, hi, diag_l, hdΓ, hΓ, j1, j2, j3]

/-- Where the four conditions on the first and second derivatives hold: √−g constant to the second order, Σ_β ∂g^{αβ}/∂x_β and
Σ_μν g^{μν} Γ^α_μν zero, and the first derivatives of both the array W. -/
theorem harm_at (W : Fin 4 → Fin 4 → ℝ) (a1 : ∀ c, ∑ a, sg a * D1 g y a a c = 0)
    (a2 : ∀ a, ∑ j, sg j * (D1 g y a j j - D1 g y j j a / 2) = 0)
    (a3 : ∀ c d, ∑ a, sg a * H2 g y a a c d - ∑ a, ∑ b, sg a * sg b * D1 g y a b c * D1 g y a b d = 0)
    (a4 : ∀ a d, ∑ j, sg j * (H2 g y a j j d - H2 g y j j a d / 2)
        - ∑ j, ∑ k, sg j * sg k * D1 g y j k d * (D1 g y a j k - D1 g y j k a / 2) = -(sg a * W a d)) :
    (∀ a, pd (fun z => (g z).det) a y = 0) ∧ (∀ a b, pd2 (fun z => (g z).det) a b y = 0) ∧
    (∀ α, ∑ β, pd (fun z => (g z)⁻¹ α β) β y = 0) ∧
    (∀ α, ∑ μ, ∑ ν, (g y)⁻¹ μ ν * Γ g μ ν α y = 0) ∧
    (∀ α c, ∑ β, pd2 (fun z => (g z)⁻¹ α β) β c y = W α c) ∧
    ∀ α c, pd (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * Γ g μ ν α z) c y = W α c := by
  have hC := fun a b => C2at hU hC2 hy a b
  obtain ⟨l1, l2⟩ := lgs_eta hU hC2 hs hd hy hη
  have k1 : ∀ a, pd (lgs g) a y = 0 := fun a => by rw [l1, a1]; ring
  have k2 : ∀ a b, pd2 (lgs g) a b y = 0 := fun a b => by rw [l2]; linear_combination (1 / 2 : ℝ) * a3 a b
  have dj := det_jet_of_lgs hC (hd y hy) k1 k2
  have Y0 : ∀ α, ∑ μ, ∑ ν, (g y)⁻¹ μ ν * Γ g μ ν α y = 0 := fun α => by
    rw [(con_eta hU hC2 hs hd hy hη α).1, a2]; ring
  have Y1 : ∀ α c, pd (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * Γ g μ ν α z) c y = W α c := fun α c => by
    rw [(con_eta hU hC2 hs hd hy hη α).2 c, a4]
    simp only [a2, mul_zero, sum_const_zero]
    linear_combination W α c * sg_sq α
  refine ⟨dj.1, dj.2, fun α => ?_, Y0, fun α c => ?_, Y1⟩
  · have h := con_eq hU hC2 hs hd hy α
    rw [Y0] at h
    simp only [k1, mul_zero, sum_const_zero, add_zero] at h
    exact h.symm
  · rw [← con_pd hU hC2 hs hd hy k1 k2, Y1]

end Point

/-! ## The coordinates -/

/-- The substitution of the second degree followed by that of the third. -/
noncomputable def qc (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (z : Pt) : Pt := cub C (qd B z)

theorem coords_harm {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U)
    (hL : Lor (g x)) (W : Fin 4 → Fin 4 → ℝ) :
    ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
      gpull g φ y₀ = diagonal sg ∧
      (∀ a, pd (fun y => (gpull g φ y).det) a y₀ = 0) ∧
      (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) ∧
      (∀ α, ∑ β, pd (fun y => (gpull g φ y)⁻¹ α β) β y₀ = 0) ∧
      (∀ α, ∑ μ, ∑ ν, (gpull g φ y₀)⁻¹ μ ν * Γ (gpull g φ) μ ν α y₀ = 0) ∧
      (∀ α c, ∑ β, pd2 (fun y => (gpull g φ y)⁻¹ α β) β c y₀ = W α c) ∧
      (∀ α c, pd (fun y => ∑ μ, ∑ ν, (gpull g φ y)⁻¹ μ ν * Γ (gpull g φ) μ ν α y) c y₀ = W α c) := by
  obtain ⟨V₀, ψ, hV₀, h0V₀, hm, hψ, hJψ, hψ0, hη, hp⟩ := exists_normal hg hx hL
  have hg₁ : Fld 2 (gpull g ψ) V₀ := gpull_fld hg hV₀ hm hψ hJψ
  obtain ⟨B, C, hB, ⟨C1, C2⟩, q1, q2, q3, q4⟩ := quad_cubic_exists sg (fun i => by fin_cases i <;> simp [sg])
    (H2 (gpull g ψ) 0) (H2_sy hg₁ h0V₀).2 W
  -- the substitution of the third degree
  have hjc := jac_cub_zero C1 C2
  have c0 : cub C 0 = 0 := by funext a; simp [cub]
  have q0 : qd B 0 = 0 := by funext a; simp [qd]
  have hcd : ∀ z, DifferentiableAt ℝ (cub C) z := fun z =>
    differentiableAt_pi.2 fun a => (cub_cd (n := 1) C a).differentiable one_ne_zero z
  have hqd : ∀ z, DifferentiableAt ℝ (qd B) z := fun z =>
    differentiableAt_pi.2 fun a => (qd_cd (n := 1) B a).differentiable one_ne_zero z
  have hdetc : Continuous fun z => (jac (cub C) z).det :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      ((cub_cd (n := 1) C i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hcubc : Continuous (cub C) := continuous_pi fun a => (cub_cd (n := 1) C a).continuous
  have hV₁ : IsOpen {z | cub C z ∈ V₀ ∧ (jac (cub C) z).det ≠ 0} :=
    (hV₀.preimage hcubc).inter (isOpen_ne_fun hdetc continuous_const)
  have h0V₁ : (0 : Pt) ∈ {z | cub C z ∈ V₀ ∧ (jac (cub C) z).det ≠ 0} :=
    ⟨by rw [c0]; exact h0V₀, by rw [hjc, det_one]; exact one_ne_zero⟩
  have hg₂ : Fld 2 (gpull (gpull g ψ) (cub C)) {z | cub C z ∈ V₀ ∧ (jac (cub C) z).det ≠ 0} :=
    gpull_fld hg₁ hV₁ (fun z hz => hz.1) (fun a => (cub_cd C a).contDiffOn) (fun z hz => hz.2)
  obtain ⟨b0, b1, b2⟩ := gpull_cub_jet C1 C2 hg₁ h0V₀ hη hp
  obtain ⟨d0, d1, d2⟩ := gpull_qd_jet hB hg₂ h0V₁ b0 b1
  -- both substitutions
  have hqc : ∀ {n : WithTop ℕ∞} (a : Fin 4), ContDiff ℝ n fun z => qc B C z a := fun a =>
    (cub_cd C a).comp (contDiff_pi.2 fun b => qd_cd B b)
  have hqcd : ∀ z, DifferentiableAt ℝ (qc B C) z := fun z =>
    differentiableAt_pi.2 fun a => (hqc (n := 1) a).differentiable one_ne_zero z
  have hc2 := fun z => gpull_comp (g := gpull g ψ) (ψ := cub C) (φ := qd B) (hcd _) (hqd z)
  have hj : jac (qc B C) 0 = 1 := by
    have := (hc2 0).1
    rw [q0, hjc, jac_qd_zero hB, one_mul] at this
    exact this
  have hqcc : Continuous (qc B C) := continuous_pi fun a => (hqc (n := 1) a).continuous
  have hdetq : Continuous fun z => (jac (qc B C) z).det :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      ((hqc (n := 1) i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  set V : Set Pt := {z | qc B C z ∈ V₀ ∧ (jac (qc B C) z).det ≠ 0} with hVdef
  have hV : IsOpen V := (hV₀.preimage hqcc).inter (isOpen_ne_fun hdetq continuous_const)
  have h0V : (0 : Pt) ∈ V :=
    ⟨by show cub C (qd B 0) ∈ V₀; rw [q0, c0]; exact h0V₀, by rw [hj, det_one]; exact one_ne_zero⟩
  have hψd : ∀ z ∈ V₀, DifferentiableAt ℝ ψ z := fun z hz =>
    differentiableAt_pi.2 fun a => ((hψ a).contDiffAt (hV₀.mem_nhds hz)).differentiableAt (by norm_num)
  have hcomp := fun z (hz : z ∈ V) => gpull_comp (g := g) (ψ := ψ) (φ := qc B C) (hψd _ hz.1) (hqcd z)
  have hφ : ∀ a, ContDiffOn ℝ 3 (fun z => ψ (qc B C z) a) V := fun a =>
    (hψ a).comp (contDiff_pi.2 fun b => hqc b).contDiffOn fun z hz => hz.1
  have hJ : ∀ z ∈ V, (jac (fun z => ψ (qc B C z)) z).det ≠ 0 := fun z hz => by
    rw [(hcomp z hz).1, det_mul]; exact mul_ne_zero (hJψ _ hz.1) hz.2
  have hmap : ∀ z ∈ V, ψ (qc B C z) ∈ U := fun z hz => hm _ hz.1
  have hg₃ : Fld 2 (gpull g fun z => ψ (qc B C z)) V := gpull_fld hg hV hmap hφ hJ
  -- the new g_μν on V are those of the two substitutions
  have eq : ∀ z ∈ V, gpull g (fun z => ψ (qc B C z)) z = gpull (gpull (gpull g ψ) (cub C)) (qd B) z := fun z hz =>
    (hcomp z hz).2.symm.trans (hc2 z).2.symm
  have ev : ∀ i m, (fun z => gpull g (fun z => ψ (qc B C z)) z i m) =ᶠ[𝓝 0]
      fun z => gpull (gpull (gpull g ψ) (cub C)) (qd B) z i m :=
    fun i m => by filter_upwards [hV.mem_nhds h0V] with z hz using by rw [eq z hz]
  have n0 : gpull g (fun z => ψ (qc B C z)) 0 = diagonal sg := (eq 0 h0V).trans d0
  have nD : D1 (gpull g fun z => ψ (qc B C z)) 0 = qD B := by
    funext i m c
    show pd (fun z => gpull g (fun z => ψ (qc B C z)) z i m) c 0 = _
    rw [pd_eq_of_eventuallyEq (ev i m) c]; exact d1 i m c
  have nH : H2 (gpull g fun z => ψ (qc B C z)) 0 = qH sg (H2 (gpull g ψ) 0) B C := by
    funext i j k l
    exact ((pd2_congr (ev i j) k l).trans (d2 i j k l)).trans (by rw [b2]; rfl)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := harm_at hg₃.1 hg₃.2.1 hg₃.2.2.1 hg₃.2.2.2 h0V n0 W
    (by rw [nD]; exact q1) (by rw [nD]; exact q2) (by rw [nD, nH]; exact q3) (by rw [nD, nH]; exact q4)
  obtain ⟨W', hW', h0W', hinj⟩ := injOn_near (φ := fun z => ψ (qc B C z))
    ((contDiffAt_pi.2 fun a => ((hφ a).contDiffAt (hV.mem_nhds h0V)).of_le (by norm_num))) (hJ 0 h0V)
  exact ⟨V ∩ W', fun z => ψ (qc B C z), 0, hV.inter hW', ⟨h0V, h0W'⟩,
    by show ψ (cub C (qd B 0)) = x; rw [q0, c0, hψ0],
    fun z hz => hmap z hz.1, hinj.mono Set.inter_subset_right, fun a => (hφ a).mono Set.inter_subset_left,
    fun z hz => hJ z hz.1, n0, f1, f2, f3, f4, f5, f6⟩

theorem coordHarmonicPoint : CoordHarmonicPoint := by
  intro U g hU hC2 hs hd x hx hL W
  exact coords_harm ⟨hU, hC2, hs, hd⟩ hx hL W

/-- In coordinates in which the second derivatives of det g' vanish at y₀ and the first derivatives of Σ_β ∂g'^{αβ}/∂x'_β
there are an array W with Σ_α W_αα ≠ G at x, the first derivatives of the g'_μν do not all vanish at y₀ (leg 80f, (i)). -/
theorem coordHarmonicPoint_first {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U)
    {V : Set Pt} {φ : Pt → Pt} {y₀ : Pt} (hV : IsOpen V) (hy : y₀ ∈ V) (hφx : φ y₀ = x) (hm : Set.MapsTo φ V U)
    (hφ : ∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) (hJ : ∀ y ∈ V, (jac φ y).det ≠ 0)
    (h2 : ∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) (W : Fin 4 → Fin 4 → ℝ)
    (hW : ∀ α c, ∑ β, pd2 (fun y => (gpull g φ y)⁻¹ α β) β c y₀ = W α c) (hne : ∑ α, W α α ≠ scal g (ricci g) x) :
    ¬ ∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0 := fun h0 => by
  have k := ((coordScalar U g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 x hx).1 V φ y₀ hV hy hφx hm hφ hJ h0 h2).1
  exact hne (by rw [k]; exact (sum_congr rfl fun α _ => hW α α).symm)

/-- One field with the signature of the statement and G = 1 at the point 0 (leg 51f's `gsc_test`): coordinates as in
`CoordHarmonicPoint` for W = 0, and for the array W with W₀₀ = 3, W₀₁ = 2 and all other entries 0 (trace 3, not symmetric); in
both some first derivative of the g'_μν is not 0 at y₀. -/
theorem coordHarmonicPoint_test : ∃ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), Fld 2 g U ∧ (0 : Pt) ∈ U ∧ Lor (g 0) ∧
    scal g (ricci g) 0 = 1 ∧
    ∀ W : Fin 4 → Fin 4 → ℝ, (W = fun _ _ => 0) ∨ (W = fun α c => if α = 0 then (if c = 0 then 3 else if c = 1 then 2 else 0) else 0) →
    ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = 0 ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧ gpull g φ y₀ = diagonal sg ∧
      (∀ a, pd (fun y => (gpull g φ y).det) a y₀ = 0) ∧
      (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) ∧
      (∀ α, ∑ β, pd (fun y => (gpull g φ y)⁻¹ α β) β y₀ = 0) ∧
      (∀ α, ∑ μ, ∑ ν, (gpull g φ y₀)⁻¹ μ ν * Γ (gpull g φ) μ ν α y₀ = 0) ∧
      (∀ α c, ∑ β, pd2 (fun y => (gpull g φ y)⁻¹ α β) β c y₀ = W α c) ∧
      (∀ α c, pd (fun y => ∑ μ, ∑ ν, (gpull g φ y)⁻¹ μ ν * Γ (gpull g φ) μ ν α y) c y₀ = W α c) ∧
      ¬ ∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0 := by
  obtain ⟨U, h0, hg, hL, h1⟩ := Einstein1916.Hamilton.gsc_test
  have h1' : scal (Einstein1916.Hamilton.gq Einstein1916.Hamilton.H1) (ricci (Einstein1916.Hamilton.gq Einstein1916.Hamilton.H1)) 0
      = 1 := by rw [← h1]; exact (gsc_eq hg h0).symm
  refine ⟨U, _, hg, h0, hL 0 h0, h1', fun W hW => ?_⟩
  obtain ⟨V, φ, y₀, hV, hy, hφ, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := coords_harm hg h0 (hL 0 h0) W
  refine ⟨V, φ, y₀, hV, hy, hφ, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
    coordHarmonicPoint_first hg h0 hV hy hφ w1 w3 w4 w7 W w10 ?_⟩
  rw [h1']
  rcases hW with rfl | rfl
  · simp
  · simp

end Einstein1915.Nov25
