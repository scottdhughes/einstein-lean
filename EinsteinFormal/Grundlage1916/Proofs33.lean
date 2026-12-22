import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs32
import EinsteinFormal.Grundlage1916.Statements33

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 17, leg 33

The nine Props of `Statements33.lean`.

* Calculus: a constant comes out of ∂ and ∂² with no differentiability (`fderiv_const_smul_field`; `pd_cmul`,
  `pd2_cmul`); ∂, ∂² and ∂³ agree for functions equal on an open set (`pd_congr_on`, `pd2_congr_on`, `pd3_congr_on`);
  ∂² is additive on functions C² near the point (`pd2_add_on`, `pd2_sum_on`); three derivatives of a function C³ on an
  open set commute (`pd3_swap12`, `pd3_swap23`, `pd3_cyc`). The ladder: where g is C³ with det g ≠ 0 on an open set,
  g^{μν} is C³ (leg 3's `contDiffAt_inv`), and ∂g, [μν, α], Γ^τ_{μν} and the brackets of (52a) are C² (`gup3`, `dg2`,
  `br2`, `gam2`, `G0_2`, `B_2`, `P52a_2`).
* (52a): the contraction of the right side of (52) and the subtraction (`rhs52_trace`, `rhs52_sub`); ∂/∂x_α
  distributes over the bracket where g is C² with det g ≠ 0 (leg 31's `gup_d`, `Gam45_d`; `div52a_eq`); the
  equivalence through the contraction of the first row (`eq52a`).
* The row after (52a) is the definition of Γ, with −½ taken out of ∂² (`G0_eq`, `eqRow808`). The cancellation: the
  third term is minus the first with α ↔ σ and β ↔ λ renamed (`F808_3_eq`), and the two ∂²'s then differ in order only,
  which Schwarz's theorem removes (`cancel13`, `eqCancel808`). (54): the row splits into the three contributions where
  g is C³ (`G0_split`); the second term is −∂g^{σα}/∂x_μ on U by (31) (leg 27's `dgup_symm`; `F808_2_eq`), and its ∂² is
  −∂³g^{ασ}/∂x_α∂x_σ∂x_μ after the order of the derivatives and the symmetry of g^{μν} (`pd3_cyc`, leg 27's `gup_symm`;
  `eq54_at`, `eq54`).
* The second term of (52a): summing δ^σ_μ (`second_i`); the "oder" row through the symmetry of ∂g on U (leg 27's
  `pd_symm`; `B_oder`, `second_ii`); (29) as Jacobi's formula where det g = −1 on U (leg 27's `pd_det`;
  `trace_dg_zero`, `second_iii`); the other two terms through (31) and the order of the derivatives (`Ho2_eq`,
  `second_iv_at`, `eqSecond809`).
* (55): ∂/∂x_σ of the left side of (52a) (`div_div52a`); (54) plus the second term leave the last term of the "oder"
  row (`lhs55_general`), which √−g = 1 on U makes 0 (`Kp_zero`, `lhs55_gauge`). The field `gE`: its inverse, g^{μν},
  ∂g, smoothness, symmetry and determinant (`gE_inv`, `gup_gE`, `pd_gE`, `gE_smooth`, `gE_C3`, `gE_symm`, `gE_det`),
  g^{λβ} g^{αδ} ∂g_{λβ}/∂x_δ = e^{−x₄} at α = 4 and 0 otherwise (`Kp_gE`), its ∂² (leg 30's `pd_expk`; `pd2_expm`),
  so −¼ e^{−x₄} by the general formula (`lhs55_gE`, `eq55`).
* (56): the left side of (52a) is C¹ on U (leg 29's `contDiffAt_pd1`; `div52a_C1`), and so is t^α_σ (leg 31's
  `t49_C1`; `t49_C1On`); a current equal to −(1/κ) times it on U is conserved, by (55) where √−g = 1 (`conserve_of`);
  (52) on U gives (52a) there by `eq52a`, so t + T = −(1/κ) times the left side of (52a) there for κ ≠ 0, conserved and
  C¹ (`eq56`); then leg 31's `eq49a` for t + T (`eq49aTotal`).
* The λ family: under it (52a) gains κ(½ − λ) δ^σ_μ T (`div52a_lam`), so the current with −(½ − λ) δ^σ_μ T is −(1/κ)
  times the left side of (52a) and conserved; where the Laue scalar is differentiable, Σ_σ ∂(t + T)^σ_μ/∂x_σ =
  (½ − λ) ∂T/∂x_μ; the field (4) with `TQ` through leg 32's `div51_flat`, leg 31's `t49_flat` and leg 26's `pd_coord'`
  (`eqWhyHalf`).
* Further lemmas: the field diag(−e^{x₁}, −e^{−x₁}, −1, 1) (`gR`, √−g = 1): its Γ (`gam_gR`), H = 0 and t^α_σ = 0
  (`H47a_gR`, `t49_gR`), the left side of (52) diag(−½e^{−x₁}, −½e^{−x₁}, 0, 0) (`div51_gR`, through the products g^{σβ}
  Γ^α_{μβ} as c e^{k x₁}, `prod_gR`); with the matter `TR κ λ` a solution of the λ-system for λ ≠ ¼ (`lamSystem_gR`)
  whose Σ_σ ∂(t + T)^σ_1/∂x_σ is −e^{−x₁}(1/(2κ) + λ/(κ(1 − 4λ))) (`div_TR_gR`); so λ = ½ is the only member of the
  family with the total energy conserved for every solution (`eqWhyHalf_only_half`, the flat field with `TQ` at λ = ¼);
  at λ = ½ a solution of (52) with nonzero matter (`eq56_gR`); κ ≠ 0 needed in `Eq56` (`eq56_needs_kappa`).
-/

open Einstein1915.Nov4 (Pt pd pd2 br pd_eq_of_eventuallyEq pd_add pd_sub pd_neg pd_sum pd_const
  differentiableAt_pd pd2_comm)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

/-! ## Calculus: constants out of ∂ without differentiability, congruence on an open set, linearity on C² -/

theorem pd_cmul (c : ℝ) (f : Pt → ℝ) (a : Fin 4) (x : Pt) : pd (fun y => c * f y) a x = c * pd f a x := by
  have h : (fun y => c * f y) = c • f := rfl
  simp only [pd, h, fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply, smul_eq_mul]

theorem pd_cmul_fun (c : ℝ) (f : Pt → ℝ) (a : Fin 4) : pd (fun y => c * f y) a = fun y => c * pd f a y :=
  funext fun y => pd_cmul c f a y

theorem pd2_cmul (c : ℝ) (f : Pt → ℝ) (a b : Fin 4) (x : Pt) : pd2 (fun y => c * f y) a b x = c * pd2 f a b x := by
  show pd (pd (fun y => c * f y) a) b x = c * pd (pd f a) b x
  rw [pd_cmul_fun, pd_cmul]

theorem pd_neg_fun (f : Pt → ℝ) (a : Fin 4) : pd (fun y => -f y) a = fun y => -pd f a y :=
  funext fun _ => pd_neg f a

theorem pd2_neg (f : Pt → ℝ) (a b : Fin 4) (x : Pt) : pd2 (fun y => -f y) a b x = -pd2 f a b x := by
  show pd (pd (fun y => -f y) a) b x = -pd (pd f a) b x
  rw [pd_neg_fun, pd_neg]

theorem pd2_zero (a b : Fin 4) (x : Pt) : pd2 (fun _ => (0 : ℝ)) a b x = 0 := by
  show pd (pd (fun _ => (0 : ℝ)) a) b x = 0
  have h : pd (fun _ : Pt => (0 : ℝ)) a = fun _ => 0 := funext fun _ => pd_const 0 a
  rw [h, pd_const]

section Congr

variable {U : Set Pt} (hU : IsOpen U) {f h : Pt → ℝ} {x : Pt}

include hU in
theorem pd_congr_on (hfh : ∀ y ∈ U, f y = h y) (hx : x ∈ U) (a : Fin 4) : pd f a x = pd h a x :=
  pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hx) hfh) a

include hU in
theorem pd2_congr_on (hfh : ∀ y ∈ U, f y = h y) (hx : x ∈ U) (a b : Fin 4) : pd2 f a b x = pd2 h a b x :=
  pd_congr_on hU (fun _ hy => pd_congr_on hU hfh hy a) hx b

include hU in
theorem pd3_congr_on (hfh : ∀ y ∈ U, f y = h y) (hx : x ∈ U) (a b c : Fin 4) :
    pd (pd2 f a b) c x = pd (pd2 h a b) c x :=
  pd_congr_on hU (fun _ hy => pd2_congr_on hU hfh hy a b) hx c

include hU in
theorem pd2_add_on (hf : ∀ y ∈ U, ContDiffAt ℝ 2 f y) (hh : ∀ y ∈ U, ContDiffAt ℝ 2 h y) (hx : x ∈ U) (a b : Fin 4) :
    pd2 (fun y => f y + h y) a b x = pd2 f a b x + pd2 h a b x := by
  show pd (pd (fun y => f y + h y) a) b x = pd (pd f a) b x + pd (pd h a) b x
  rw [pd_congr_on hU (h := fun y => pd f a y + pd h a y)
    (fun y hy => pd_add ((hf y hy).differentiableAt two_ne_zero) ((hh y hy).differentiableAt two_ne_zero) a) hx b]
  exact pd_add (differentiableAt_pd (hf x hx) a) (differentiableAt_pd (hh x hx) a) b

include hU in
theorem pd2_sum_on {F : Fin 4 → Pt → ℝ} (hF : ∀ i, ∀ y ∈ U, ContDiffAt ℝ 2 (F i) y) (hx : x ∈ U) (a b : Fin 4) :
    pd2 (fun y => ∑ i, F i y) a b x = ∑ i, pd2 (F i) a b x := by
  show pd (pd (fun y => ∑ i, F i y) a) b x = ∑ i, pd (pd (F i) a) b x
  rw [pd_congr_on hU (h := fun y => ∑ i, pd (F i) a y)
    (fun y hy => pd_sum (fun i => (hF i y hy).differentiableAt two_ne_zero) a) hx b]
  exact pd_sum (fun i => differentiableAt_pd (hF i x hx) a) b

end Congr

theorem contDiffAt_pd2' {f : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 3 f y) (c : Fin 4) : ContDiffAt ℝ 2 (pd f c) y := by
  show ContDiffAt ℝ 2 (fun z => fderiv ℝ f z (Pi.single c 1)) y
  exact (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const

/-- The order of three derivatives: the first two (Schwarz on the open set) and the last two (Schwarz on ∂f). -/
theorem pd3_swap12 {U : Set Pt} (hU : IsOpen U) {f : Pt → ℝ} (hf : ∀ y ∈ U, ContDiffAt ℝ 3 f y) {x : Pt} (hx : x ∈ U)
    (a b c : Fin 4) : pd (pd2 f a b) c x = pd (pd2 f b a) c x :=
  pd_congr_on hU (fun y hy => pd2_comm ((hf y hy).of_le (by norm_num)) a b) hx c

theorem pd3_swap23 {f : Pt → ℝ} {x : Pt} (hf : ContDiffAt ℝ 3 f x) (a b c : Fin 4) :
    pd (pd2 f a b) c x = pd (pd2 f a c) b x :=
  pd2_comm (contDiffAt_pd2' hf a) b c

theorem pd3_cyc {U : Set Pt} (hU : IsOpen U) {f : Pt → ℝ} (hf : ∀ y ∈ U, ContDiffAt ℝ 3 f y) {x : Pt} (hx : x ∈ U)
    (a b c : Fin 4) : pd (pd2 f a b) c x = pd (pd2 f b c) a x := by
  rw [pd3_swap12 hU hf hx, pd3_swap23 (hf x hx)]

/-! ## The ladder: g C³ ⟹ g^{μν} C³, ∂g C², [μν, α] C², Γ C² -/

section Reg

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
  (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hdet : ∀ y ∈ U, (g y).det ≠ 0)

include hU hC3 in
theorem g3at {y : Pt} (hy : y ∈ U) (μ ν : Fin 4) : ContDiffAt ℝ 3 (fun z => g z μ ν) y :=
  (hC3 μ ν).contDiffAt (hU.mem_nhds hy)

include hU hC3 hdet in
theorem gup3 {y : Pt} (hy : y ∈ U) (μ ν : Fin 4) : ContDiffAt ℝ 3 (fun z => gup (g z) μ ν) y := by
  simp only [gup_apply]
  exact Einstein1915.Nov4.contDiffAt_inv (g3at hU hC3 hy) (hdet y hy) ν μ

include hU hC3 hdet in
theorem gup2 {y : Pt} (hy : y ∈ U) (μ ν : Fin 4) : ContDiffAt ℝ 2 (fun z => gup (g z) μ ν) y :=
  (gup3 hU hC3 hdet hy μ ν).of_le (by norm_num)

include hU hC3 in
theorem dg2 {y : Pt} (hy : y ∈ U) (μ ν c : Fin 4) : ContDiffAt ℝ 2 (pd (fun z => g z μ ν) c) y :=
  contDiffAt_pd2' (g3at hU hC3 hy μ ν) c

include hU hC3 in
theorem br2 {y : Pt} (hy : y ∈ U) (μ ν α : Fin 4) : ContDiffAt ℝ 2 (br g μ ν α) y := by
  show ContDiffAt ℝ 2 (fun x => 1 / 2 * (pd (fun y => g y μ α) ν x + pd (fun y => g y ν α) μ x
    - pd (fun y => g y μ ν) α x)) y
  exact contDiffAt_const.mul (((dg2 hU hC3 hy μ α ν).add (dg2 hU hC3 hy ν α μ)).sub (dg2 hU hC3 hy μ ν α))

include hU hC3 hdet in
theorem gam2 {y : Pt} (hy : y ∈ U) (μ ν τ : Fin 4) : ContDiffAt ℝ 2 (Gam45 g μ ν τ) y := by
  show ContDiffAt ℝ 2 (fun z => -∑ α, gup (g z) τ α * br g μ ν α z) y
  exact (ContDiffAt.sum fun α _ => (gup2 hU hC3 hdet hy τ α).mul (br2 hU hC3 hy μ ν α)).neg

include hU hC3 hdet in
/-- g^{σβ} g^{αλ} ∂g_{ab}/∂x_c summed over β and λ, with a, b, c functions of β, λ: C². -/
theorem gg_dg2 {y : Pt} (hy : y ∈ U) (σ α : Fin 4) (a b c : Fin 4 → Fin 4 → Fin 4) :
    ContDiffAt ℝ 2 (fun z => ∑ β, ∑ l, gup (g z) σ β * gup (g z) α l * pd (fun w => g w (a β l) (b β l)) (c β l) z) y :=
  ContDiffAt.sum fun β _ => ContDiffAt.sum fun l _ =>
    ((gup2 hU hC3 hdet hy σ β).mul (gup2 hU hC3 hdet hy α l)).mul (dg2 hU hC3 hy _ _ _)

include hU hC3 hdet in
theorem G0_2 {y : Pt} (hy : y ∈ U) (μ α σ : Fin 4) :
    ContDiffAt ℝ 2 (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z) y :=
  ContDiffAt.sum fun β _ => (gup2 hU hC3 hdet hy σ β).mul (gam2 hU hC3 hdet hy μ β α)

include hU hC3 hdet in
theorem B_2 {y : Pt} (hy : y ∈ U) (α : Fin 4) :
    ContDiffAt ℝ 2 (fun z => ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) y :=
  ContDiffAt.sum fun l _ => ContDiffAt.sum fun β _ => (gup2 hU hC3 hdet hy l β).mul (gam2 hU hC3 hdet hy l β α)

include hU hC3 hdet in
theorem P52a_2 {y : Pt} (hy : y ∈ U) (σ μ α : Fin 4) : ContDiffAt ℝ 2 (P52a g σ μ α) y := by
  show ContDiffAt ℝ 2 (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z
    - 1 / 2 * (if σ = μ then 1 else 0) * ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) y
  exact (G0_2 hU hC3 hdet hy μ α σ).sub (contDiffAt_const.mul (B_2 hU hC3 hdet hy α))

end Reg

/-! ## (52a) -/

theorem rhs52_trace (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) :
    ∑ l, rhs52 g κ T l l x = κ * (∑ α, t49 g κ α α x + laue T x) := by
  simp only [rhs52, laue, Fin.sum_univ_four, ite_true]
  ring

theorem rhs52_sub (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) (σ μ : Fin 4) :
    rhs52 g κ T σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ l, rhs52 g κ T l l x
      = -κ * (t49 g κ σ μ x + T σ μ x) := by
  rw [rhs52_trace, rhs52]
  split_ifs <;> ring

set_option maxHeartbeats 1000000 in
/-- The left side of (52a) is that of (52) minus ½δ times its contraction, where g is C² with det g ≠ 0 nearby. -/
theorem div52a_eq {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hdet : ∀ y ∈ U, (g y).det ≠ 0) {x : Pt} (hx : x ∈ U)
    (σ μ : Fin 4) :
    div52a g σ μ x = div51 g σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ l, div51 g l l x := by
  have hd : ∀ a b c d, DifferentiableAt ℝ (fun z => gup (g z) a b * Gam45 g c b d z) x := fun a b c d =>
    (gup_d hU hC2 hdet hx _ _).fun_mul (Gam45_d hU hC2 hdet hx _ _ _)
  have hA : ∀ α, DifferentiableAt ℝ (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z) x := fun α =>
    DifferentiableAt.fun_sum fun β _ => hd σ β μ α
  have hB1 : ∀ α l, DifferentiableAt ℝ (fun z => ∑ β, gup (g z) l β * Gam45 g l β α z) x := fun α l =>
    DifferentiableAt.fun_sum fun β _ => hd l β l α
  have hB : ∀ α, DifferentiableAt ℝ (fun z => ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) x := fun α =>
    DifferentiableAt.fun_sum fun l _ => hB1 α l
  have e : ∀ α, pd (P52a g σ μ α) α x = ∑ β, pd (fun z => gup (g z) σ β * Gam45 g μ β α z) α x
      - 1 / 2 * (if σ = μ then 1 else 0) * ∑ l, ∑ β, pd (fun z => gup (g z) l β * Gam45 g l β α z) α x := by
    intro α
    show pd (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z
      - 1 / 2 * (if σ = μ then 1 else 0) * ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α x = _
    rw [pd_sub (hA α) ((hB α).const_mul _), pd_cmul,
      pd_sum (F := fun β z => gup (g z) σ β * Gam45 g μ β α z) (fun β => hd σ β μ α),
      pd_sum (F := fun l z => ∑ β, gup (g z) l β * Gam45 g l β α z) (fun l => hB1 α l)]
    refine congrArg₂ (· - ·) rfl (congrArg₂ (· * ·) rfl ?_)
    exact Finset.sum_congr rfl fun l _ =>
      pd_sum (F := fun β z => gup (g z) l β * Gam45 g l β α z) (fun β => hd l β l α) α
  simp only [div52a, e, Finset.sum_sub_distrib, div51, ← Finset.mul_sum]
  refine congrArg₂ (· - ·) rfl (congrArg₂ (· * ·) rfl ?_)
  rw [Finset.sum_comm]

theorem eq52a : Eq52a := by
  refine ⟨fun g κ T x => ⟨rhs52_trace g κ T x, rhs52_sub g κ T x⟩, fun U g hU hC2 hdet x hx => ?_⟩
  have hD := div52a_eq hU hC2 hdet hx
  refine ⟨hD, fun κ T => ⟨fun h σ μ => ?_, fun h σ μ => ?_⟩⟩
  · rw [hD, h, ← rhs52_sub]
    simp only [h]
  · have htr : ∑ l, div51 g l l x = κ * (∑ α, t49 g κ α α x + laue T x) := by
      have h4 := fun l => (hD l l).symm.trans (h l l)
      simp only [ite_true, Fin.sum_univ_four, laue] at h4 ⊢
      have := h4 0; have := h4 1; have := h4 2; have := h4 3
      linarith
    have := (hD σ μ).symm.trans (h σ μ)
    rw [rhs52]
    rw [htr] at this
    split_ifs at this ⊢ <;> linarith

/-! ## The row after (52a), the cancellation, (54) -/

theorem G0_eq (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ α σ : Fin 4) :
    (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z)
      = fun z => -(1 / 2) * ∑ β, ∑ l, gup (g z) σ β * gup (g z) α l
          * (pd (fun w => g w μ l) β z + pd (fun w => g w β l) μ z - pd (fun w => g w μ β) l z) := by
  funext z
  simp only [Gam45, chr23, br, Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring

theorem eqRow808 : EqRow808 := by
  intro g x μ
  simp only [G0_eq, pd2_cmul, ← Finset.mul_sum]

section Field3

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
  (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hdet : ∀ y ∈ U, (g y).det ≠ 0)

/-- The first term of the round bracket, g^{σβ} g^{αλ} ∂g_{μλ}/∂x_β. -/
noncomputable def F808_1 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ α σ : Fin 4) (z : Pt) : ℝ :=
  ∑ β, ∑ l, gup (g z) σ β * gup (g z) α l * pd (fun w => g w μ l) β z

/-- The second term, g^{σβ} g^{αλ} ∂g_{βλ}/∂x_μ. -/
noncomputable def F808_2 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ α σ : Fin 4) (z : Pt) : ℝ :=
  ∑ β, ∑ l, gup (g z) σ β * gup (g z) α l * pd (fun w => g w β l) μ z

/-- The third term with its sign, −g^{σβ} g^{αλ} ∂g_{μβ}/∂x_λ. -/
noncomputable def F808_3 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ α σ : Fin 4) (z : Pt) : ℝ :=
  ∑ β, ∑ l, gup (g z) σ β * gup (g z) α l * -pd (fun w => g w μ β) l z

theorem F808_3_eq (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ α σ : Fin 4) :
    F808_3 g μ α σ = fun z => -F808_1 g μ σ α z := by
  funext z
  simp only [F808_3, F808_1, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring)

include hU hC3 hdet in
theorem F808_1_2 {y : Pt} (hy : y ∈ U) (μ α σ : Fin 4) : ContDiffAt ℝ 2 (F808_1 g μ α σ) y :=
  gg_dg2 hU hC3 hdet hy σ α (fun _ _ => μ) (fun _ l => l) (fun β _ => β)

include hU hC3 hdet in
theorem F808_2_2 {y : Pt} (hy : y ∈ U) (μ α σ : Fin 4) : ContDiffAt ℝ 2 (F808_2 g μ α σ) y :=
  gg_dg2 hU hC3 hdet hy σ α (fun β _ => β) (fun _ l => l) (fun _ _ => μ)

include hU hC3 hdet in
theorem F808_3_2 {y : Pt} (hy : y ∈ U) (μ α σ : Fin 4) : ContDiffAt ℝ 2 (F808_3 g μ α σ) y := by
  rw [F808_3_eq]; exact (F808_1_2 hU hC3 hdet hy μ σ α).neg

include hU hC3 hdet in
/-- The cancellation: renaming α ↔ σ, β ↔ λ, then Schwarz. -/
theorem cancel13 {x : Pt} (hx : x ∈ U) (μ : Fin 4) :
    ∑ α, ∑ σ, pd2 (F808_1 g μ α σ) α σ x + ∑ α, ∑ σ, pd2 (F808_3 g μ α σ) α σ x = 0 := by
  have h3 : ∀ α σ, pd2 (F808_3 g μ α σ) α σ x = -pd2 (F808_1 g μ σ α) α σ x := fun α σ => by rw [F808_3_eq, pd2_neg]
  have hsw : ∑ α, ∑ σ, pd2 (F808_1 g μ σ α) α σ x = ∑ α, ∑ σ, pd2 (F808_1 g μ α σ) α σ x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => pd2_comm (F808_1_2 hU hC3 hdet hx μ a b) b a
  simp only [h3, Finset.sum_neg_distrib, hsw]
  ring

theorem eqCancel808 : EqCancel808 := fun _ _ hU hC3 hdet _ hx μ => cancel13 hU hC3 hdet hx μ

include hU hC3 hdet in
theorem G0_split {x : Pt} (hx : x ∈ U) (μ α σ : Fin 4) :
    pd2 (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z) α σ x
      = -(1 / 2) * (pd2 (F808_1 g μ α σ) α σ x + pd2 (F808_2 g μ α σ) α σ x + pd2 (F808_3 g μ α σ) α σ x) := by
  have e : (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z)
      = fun z => -(1 / 2) * ((F808_1 g μ α σ z + F808_2 g μ α σ z) + F808_3 g μ α σ z) := by
    rw [G0_eq]; funext z
    simp only [F808_1, F808_2, F808_3, ← Finset.sum_add_distrib]
    arith_congr
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e, pd2_cmul, pd2_add_on hU (fun y hy => (F808_1_2 hU hC3 hdet hy μ α σ).add (F808_2_2 hU hC3 hdet hy μ α σ))
    (fun y hy => F808_3_2 hU hC3 hdet hy μ α σ) hx,
    pd2_add_on hU (fun y hy => F808_1_2 hU hC3 hdet hy μ α σ) (fun y hy => F808_2_2 hU hC3 hdet hy μ α σ) hx]

end Field3

section Symm3

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
  (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
  (hdet : ∀ y ∈ U, (g y).det ≠ 0)

include hU hC3 hs hdet in
/-- (31): the second term is −∂g^{σα}/∂x_μ on U. -/
theorem F808_2_eq {y : Pt} (hy : y ∈ U) (μ α σ : Fin 4) : F808_2 g μ α σ y = -pd (fun z => gup (g z) σ α) μ y := by
  have h := dgup_symm hU hy hs (fun a b => (g3at hU hC3 hy a b).differentiableAt (by norm_num)) (hdet y hy)
    (Pi.single μ 1) σ α
  show F808_2 g μ α σ y = -(fderiv ℝ (fun z => gup (g z) σ α) y (Pi.single μ 1))
  rw [h, neg_neg]
  rfl

include hs in
theorem gup_symm_on {y : Pt} (hy : y ∈ U) (a b : Fin 4) : gup (g y) a b = gup (g y) b a :=
  gup_symm (g y) (hs y hy) a b

include hU hC3 hs hdet in
theorem eq54_at {x : Pt} (hx : x ∈ U) (μ : Fin 4) :
    ∑ α, ∑ σ, pd2 (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z) α σ x
      = 1 / 2 * ∑ α, ∑ β, pd (pd2 (fun z => gup (g z) α β) α β) μ x := by
  have h2 : ∀ α σ, pd2 (F808_2 g μ α σ) α σ x = -pd (pd2 (fun z => gup (g z) α σ) α σ) μ x := by
    intro α σ
    rw [pd2_congr_on hU (h := fun z => -pd (fun z => gup (g z) σ α) μ z) (fun y hy => F808_2_eq hU hC3 hs hdet hy μ α σ)
      hx, pd2_neg]
    arith_congr
    show pd (pd2 (fun z => gup (g z) σ α) μ α) σ x = _
    rw [pd3_cyc hU (fun y hy => gup3 hU hC3 hdet hy σ α) hx,
      pd3_congr_on hU (h := fun z => gup (g z) α σ) (fun y hy => gup_symm_on hs hy σ α) hx]
  simp only [G0_split hU hC3 hdet hx, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, h2]
  have hc := cancel13 hU hC3 hdet hx μ
  simp only [Finset.sum_neg_distrib]
  linear_combination (-(1 / 2) : ℝ) * hc

theorem eq54 : Eq54 := fun _ _ hU hC3 hs hdet _ hx μ => eq54_at hU hC3 hs hdet hx μ

end Symm3

/-! ## The second term of (52a): its row, the "oder" row, the last term, the other two -/

/-- g^{λβ} Γ^α_{λβ}, summed over λ and β. -/
noncomputable def Bf (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α : Fin 4) (z : Pt) : ℝ :=
  ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z

/-- The round bracket of the "oder" row, its first two terms. -/
noncomputable def Ho2 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α : Fin 4) (z : Pt) : ℝ :=
  ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * (pd (fun w => g w δ l) β z + pd (fun w => g w δ β) l z)

/-- g^{λβ} g^{αδ} ∂g_{λβ}/∂x_δ, the last term without its sign. -/
noncomputable def Kp (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α : Fin 4) (z : Pt) : ℝ :=
  ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * pd (fun w => g w l β) δ z

theorem second_i (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (μ : Fin 4) :
    ∑ α, ∑ σ, pd2 (fun z => -(1 / 2) * (if σ = μ then 1 else 0) * ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α σ x
      = -(1 / 2) * ∑ α, pd2 (fun z => ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α μ x := by
  have h : ∀ α σ, pd2 (fun z => -(1 / 2) * (if σ = μ then 1 else 0) * ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α σ x
      = (-(1 / 2) * (if σ = μ then 1 else 0)) * pd2 (fun z => ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α σ x :=
    fun α σ => pd2_cmul _ (fun z => ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α σ x
  simp only [h]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem B_oder {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) {z : Pt} (hz : z ∈ U) (α : Fin 4) :
    Bf g α z = -(1 / 2) * ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ
      * (pd (fun w => g w δ l) β z + pd (fun w => g w δ β) l z - pd (fun w => g w l β) δ z) := by
  simp only [Bf, Gam45, chr23, br, Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [pd_symm hU hz hs l δ β, pd_symm hU hz hs β δ l]
  ring

theorem second_ii : ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    ∀ x ∈ U, ∀ μ,
      -(1 / 2) * ∑ α, pd2 (fun z => ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α μ x
        = 1 / 4 * ∑ α, pd2 (fun z => ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ
            * (pd (fun w => g w δ l) β z + pd (fun w => g w δ β) l z - pd (fun w => g w l β) δ z)) α μ x := by
  intro U g hU hs x hx μ
  have h : ∀ α, pd2 (fun z => ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α μ x
      = -(1 / 2) * pd2 (fun z => ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ
          * (pd (fun w => g w δ l) β z + pd (fun w => g w δ β) l z - pd (fun w => g w l β) δ z)) α μ x := by
    intro α
    rw [← pd2_cmul]
    exact pd2_congr_on hU (fun y hy => B_oder hU hs hy α) hx α μ
  simp only [h, ← Finset.mul_sum]
  ring

/-- √−g = 1 on an open set: g^{λβ} ∂g_{λβ}/∂x_δ = 0 there ((29) with the logarithm of 1). -/
theorem trace_dg_zero {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (h1 : ∀ y ∈ U, sqrtg g y = 1) {y : Pt} (hy : y ∈ U)
    (δ : Fin 4) : ∑ l, ∑ β, gup (g y) l β * pd (fun w => g w l β) δ y = 0 := by
  have hm : ∀ z ∈ U, (g z).det = -1 := fun z hz => by
    have := Real.sqrt_eq_one.mp (h1 z hz); linarith
  have hd := pd_det (fun a b => ((hC1 a b).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero)
    (by rw [hm y hy]; norm_num) δ
  rw [pd_congr_on hU (h := fun _ => (-1 : ℝ)) hm hy δ, pd_const, hm y hy] at hd
  linarith

theorem second_iii : ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → (∀ y ∈ U, sqrtg g y = 1) → ∀ x ∈ U, ∀ μ,
      1 / 4 * ∑ α, pd2 (fun z => ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * -pd (fun w => g w l β) δ z) α μ x
        = 0 := by
  intro U g hU hC1 h1 x hx μ
  have h0 : ∀ α, ∀ z ∈ U,
      (∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * -pd (fun w => g w l β) δ z) = (fun _ => (0 : ℝ)) z := by
    intro α z hz
    have e : (∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * -pd (fun w => g w l β) δ z)
        = -∑ δ, gup (g z) α δ * ∑ l, ∑ β, gup (g z) l β * pd (fun w => g w l β) δ z := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [sum_rot3']
      exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => by ring
    simp only [e, trace_dg_zero hU hC1 h1 hz, mul_zero, Finset.sum_const_zero, neg_zero]
  simp only [fun α => pd2_congr_on hU (h0 α) hx α μ, pd2_zero, Finset.sum_const_zero, mul_zero]

section Symm3b

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
  (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
  (hdet : ∀ y ∈ U, (g y).det ≠ 0)

include hU hC3 hs hdet in
/-- (31): the first two terms of the "oder" bracket are −2 ∂g^{αβ}/∂x_β on U. -/
theorem Ho2_eq {z : Pt} (hz : z ∈ U) (α : Fin 4) :
    Ho2 g α z = -2 * ∑ β, pd (fun w => gup (g w) α β) β z := by
  set X := ∑ β, ∑ δ, ∑ l, gup (g z) α δ * gup (g z) β l * pd (fun w => g w δ l) β z with hX
  have h31 : ∑ β, pd (fun w => gup (g w) α β) β z = -X := by
    rw [hX, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    exact dgup_symm hU hz hs (fun a b => (g3at hU hC3 hz a b).differentiableAt (by norm_num)) (hdet z hz)
      (Pi.single β 1) α β
  have t1 : ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * pd (fun w => g w δ l) β z = X := by
    rw [hX, sum_rot3]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun l _ => ?_
    rw [gup_symm (g z) (hs z hz) l β]; ring
  have t2 : ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * pd (fun w => g w δ β) l z = X := by
    rw [hX]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun l _ => by ring
  have e : Ho2 g α z = ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * pd (fun w => g w δ l) β z
      + ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * pd (fun w => g w δ β) l z := by
    simp only [Ho2, mul_add, Finset.sum_add_distrib]
  rw [e, t1, t2, h31]; ring

include hU hC3 hdet in
theorem Ho2_2 {y : Pt} (hy : y ∈ U) (α : Fin 4) : ContDiffAt ℝ 2 (Ho2 g α) y :=
  ContDiffAt.sum fun l _ => ContDiffAt.sum fun β _ => ContDiffAt.sum fun δ _ =>
    ((gup2 hU hC3 hdet hy l β).mul (gup2 hU hC3 hdet hy α δ)).mul ((dg2 hU hC3 hy δ l β).add (dg2 hU hC3 hy δ β l))

include hU hC3 hdet in
theorem Kp_2 {y : Pt} (hy : y ∈ U) (α : Fin 4) : ContDiffAt ℝ 2 (Kp g α) y :=
  ContDiffAt.sum fun l _ => ContDiffAt.sum fun β _ => ContDiffAt.sum fun δ _ =>
    ((gup2 hU hC3 hdet hy l β).mul (gup2 hU hC3 hdet hy α δ)).mul (dg2 hU hC3 hy l β δ)

include hU hC3 hs hdet in
theorem second_iv_at {x : Pt} (hx : x ∈ U) (μ : Fin 4) :
    1 / 4 * ∑ α, pd2 (Ho2 g α) α μ x = -(1 / 2) * ∑ α, ∑ β, pd (pd2 (fun z => gup (g z) α β) α β) μ x := by
  have h : ∀ α, pd2 (Ho2 g α) α μ x = -2 * ∑ β, pd (pd2 (fun z => gup (g z) α β) α β) μ x := by
    intro α
    rw [pd2_congr_on hU (h := fun z => -2 * ∑ β, pd (fun w => gup (g w) α β) β z)
      (fun y hy => Ho2_eq hU hC3 hs hdet hy α) hx, pd2_cmul,
      pd2_sum_on hU (fun β y hy => contDiffAt_pd2' (gup3 hU hC3 hdet hy α β) β) hx]
    arith_congr
    exact Finset.sum_congr rfl fun β _ => pd3_swap12 hU (fun y hy => gup3 hU hC3 hdet hy α β) hx β α μ
  simp only [h, ← Finset.mul_sum]
  ring

end Symm3b

theorem eqSecond809 : EqSecond809 := by
  refine ⟨second_i, second_ii, second_iii, fun U g hU hC3 hs hdet x hx μ => ?_⟩
  exact second_iv_at hU hC3 hs hdet hx μ

/-! ## (55) -/

section F55

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
  (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
  (hdet : ∀ y ∈ U, (g y).det ≠ 0)

include hU hC3 hdet in
theorem div_div52a {x : Pt} (hx : x ∈ U) (μ : Fin 4) :
    ∑ σ, pd (div52a g σ μ) σ x = ∑ α, ∑ σ, pd2 (P52a g σ μ α) α σ x := by
  have e : ∀ σ, pd (div52a g σ μ) σ x = ∑ α, pd (pd (P52a g σ μ α) α) σ x := fun σ =>
    pd_sum (F := fun α y => pd (P52a g σ μ α) α y) (fun α => differentiableAt_pd (P52a_2 hU hC3 hdet hx σ μ α) α) σ
  simp only [e]
  rw [Finset.sum_comm]
  rfl

include hU hC3 hs hdet in
theorem lhs55_general {x : Pt} (hx : x ∈ U) (μ : Fin 4) :
    ∑ α, ∑ σ, pd2 (P52a g σ μ α) α σ x = -(1 / 4) * ∑ α, pd2 (Kp g α) α μ x := by
  have hP : ∀ σ α, pd2 (P52a g σ μ α) α σ x = pd2 (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z) α σ x
      + pd2 (fun z => -(1 / 2) * (if σ = μ then 1 else 0) * ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α σ x := by
    intro σ α
    have e : P52a g σ μ α = fun z => (∑ β, gup (g z) σ β * Gam45 g μ β α z)
        + -(1 / 2) * (if σ = μ then 1 else 0) * ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z := by
      funext z; simp only [P52a]; ring
    rw [e, pd2_add_on hU (fun y hy => G0_2 hU hC3 hdet hy μ α σ)
      (fun y hy => contDiffAt_const.mul (B_2 hU hC3 hdet hy α)) hx]
  have hoder : ∀ α, pd2 (fun z => ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ
      * (pd (fun w => g w δ l) β z + pd (fun w => g w δ β) l z - pd (fun w => g w l β) δ z)) α μ x
        = pd2 (Ho2 g α) α μ x - pd2 (Kp g α) α μ x := by
    intro α
    have e : (fun z => ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ
        * (pd (fun w => g w δ l) β z + pd (fun w => g w δ β) l z - pd (fun w => g w l β) δ z))
          = fun z => Ho2 g α z + -1 * Kp g α z := by
      funext z
      simp only [Ho2, Kp, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => by ring
    rw [e, pd2_add_on hU (fun y hy => Ho2_2 hU hC3 hdet hy α) (fun y hy => contDiffAt_const.mul (Kp_2 hU hC3 hdet hy α))
      hx, pd2_cmul]
    ring
  simp only [hP, Finset.sum_add_distrib]
  rw [eq54_at hU hC3 hs hdet hx μ, second_i, second_ii U g hU hs x hx μ]
  simp only [hoder]
  rw [Finset.sum_sub_distrib, mul_sub, second_iv_at hU hC3 hs hdet hx μ]
  ring

end F55

theorem Kp_zero {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (h1 : ∀ y ∈ U, sqrtg g y = 1) {x : Pt} (hx : x ∈ U)
    (α μ : Fin 4) : pd2 (Kp g α) α μ x = 0 := by
  have h0 : ∀ z ∈ U, Kp g α z = (fun _ => (0 : ℝ)) z := by
    intro z hz
    have e : Kp g α z = ∑ δ, gup (g z) α δ * ∑ l, ∑ β, gup (g z) l β * pd (fun w => g w l β) δ z := by
      simp only [Kp, Finset.mul_sum]
      rw [sum_rot3']
      exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => by ring
    simp only [e, trace_dg_zero hU hC1 h1 hz, mul_zero, Finset.sum_const_zero]
  rw [pd2_congr_on hU h0 hx, pd2_zero]

theorem lhs55_gauge {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (h1 : ∀ y ∈ U, sqrtg g y = 1) {x : Pt} (hx : x ∈ U) (μ : Fin 4) :
    ∑ α, ∑ σ, pd2 (P52a g σ μ α) α σ x = 0 := by
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => det_of_sqrtg (h1 y hy)
  rw [lhs55_general hU hC3 hs hdet hx μ]
  simp only [Kp_zero hU (fun a b => (hC3 a b).of_le (by norm_num)) h1 hx, Finset.sum_const_zero, mul_zero]

/-! ### The field diag(−1, −1, −1, e^{x₄}) -/

theorem gE_inv (z : Pt) : (gE z)⁻¹ = Matrix.diagonal ![-1, -1, -1, Real.exp (-z 3)] := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [gE]
  rw [diagonal_mul_diagonal, ← diagonal_one]
  arith_congr
  funext i
  fin_cases i <;> simp [← Real.exp_add]

theorem gup_gE (z : Pt) (a b : Fin 4) :
    gup (gE z) a b = if b = a then ![-1, -1, -1, Real.exp (-z 3)] b else 0 := by
  rw [gup_apply, gE_inv, diagonal_apply]

theorem pd_gE (l β δ : Fin 4) (z : Pt) :
    pd (fun w => gE w l β) δ z = if l = 3 ∧ β = 3 ∧ δ = 3 then Real.exp (z 3) else 0 := by
  by_cases h : l = 3 ∧ β = 3
  · obtain ⟨rfl, rfl⟩ := h
    have e : (fun w => gE w 3 3) = fun w : Pt => Real.exp (w 3) := funext fun w => by simp [gE]
    rw [e, pd_exp1]
    by_cases hδ : δ = 3 <;> simp [hδ]
  · have e : (fun w => gE w l β) = fun _ : Pt => gE 0 l β := funext fun w => by
      fin_cases l <;> fin_cases β <;> simp_all [gE]
    rw [e, pd_const, ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]

theorem gE_smooth (μ ν : Fin 4) : ContDiff ℝ ∞ (fun z => gE z μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp [gE] <;> fun_prop

theorem gE_C3 (μ ν : Fin 4) : ContDiff ℝ 3 (fun z => gE z μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp [gE] <;> fun_prop

theorem gE_symm (z : Pt) (μ ν : Fin 4) : gE z μ ν = gE z ν μ := by
  simp only [gE, diagonal_apply]
  by_cases h : μ = ν
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem gE_det (z : Pt) : (gE z).det = -Real.exp (z 3) := by
  simp [gE, det_diagonal, Fin.prod_univ_four]

theorem Kp_gE (α : Fin 4) : Kp gE α = fun z => if α = 3 then Real.exp (-z 3) else 0 := by
  funext z
  have hin : ∀ δ, ∑ l, ∑ β, gup (gE z) l β * pd (fun w => gE w l β) δ z = if δ = 3 then 1 else 0 := by
    intro δ
    simp only [gup_gE, pd_gE, Fin.sum_univ_four]
    by_cases hδ : δ = 3
    · subst hδ; simp [← Real.exp_add]
    · simp [hδ]
  have e : Kp gE α z = ∑ δ, gup (gE z) α δ * ∑ l, ∑ β, gup (gE z) l β * pd (fun w => gE w l β) δ z := by
    simp only [Kp, Finset.mul_sum]
    rw [sum_rot3']
    exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => by ring
  rw [e]
  simp only [hin]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [gup_gE]
  by_cases hα : α = 3
  · subst hα; simp
  · simp [hα, Ne.symm hα]

theorem pd2_expm (z : Pt) : pd2 (fun w : Pt => Real.exp (-w 3)) 3 3 z = Real.exp (-z 3) := by
  have e : (fun w : Pt => Real.exp (-w 3)) = fun w : Pt => Real.exp (-1 * w 3) := funext fun w => by ring_nf
  show pd (pd (fun w : Pt => Real.exp (-w 3)) 3) 3 z = _
  have e1 : pd (fun w : Pt => Real.exp (-w 3)) 3 = fun w => -1 * Real.exp (-1 * w 3) := funext fun w => by
    rw [e, pd_expk]; simp
  rw [e1, pd_cmul, pd_expk]
  simp

theorem lhs55_gE (z : Pt) : ∑ α, ∑ σ, pd2 (P52a gE σ 3 α) α σ z = -(1 / 4) * Real.exp (-z 3) := by
  have hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => gE y μ ν) Set.univ := fun μ ν =>
    (gE_C3 μ ν).contDiffOn
  have hdet : ∀ y ∈ (Set.univ : Set Pt), (gE y).det ≠ 0 := fun y _ => by
    rw [gE_det]; exact neg_ne_zero.mpr (Real.exp_pos _).ne'
  rw [lhs55_general isOpen_univ hC3 (fun y _ => gE_symm y) hdet (Set.mem_univ z) 3]
  arith_congr
  simp only [Kp_gE, Fin.sum_univ_four]
  simp only [show ((0 : Fin 4) = 3) = False by decide, show ((1 : Fin 4) = 3) = False by decide,
    show ((2 : Fin 4) = 3) = False by decide, ite_false, ite_true, pd2_zero, pd2_expm, zero_add]

theorem eq55 : Eq55 := by
  refine ⟨fun U g hU hC3 hs hdet x hx μ => ⟨div_div52a hU hC3 hdet hx μ, ?_⟩,
    fun U g hU hC3 hs h1 x hx μ => lhs55_gauge hU hC3 hs h1 hx μ, gE_smooth, gE_symm, gE_det, lhs55_gE⟩
  rw [lhs55_general hU hC3 hs hdet hx μ]
  rfl

/-! ## (56) and (49a) for t + T -/

section F56

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
  (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hdet : ∀ y ∈ U, (g y).det ≠ 0)

include hU hC3 hdet in
theorem div52a_C1 (σ μ : Fin 4) : ContDiffOn ℝ 1 (div52a g σ μ) U := fun _ hy =>
  (ContDiffAt.sum fun α _ => contDiffAt_pd1 (P52a_2 hU hC3 hdet hy σ μ α) α).contDiffWithinAt

include hU hC3 hdet in
theorem t49_C1On (κ : ℝ) (α σ : Fin 4) : ContDiffOn ℝ 1 (t49 g κ α σ) U := fun _ hy =>
  (t49_C1 hU (fun μ ν => (hC3 μ ν).of_le (by norm_num)) hdet κ hy α σ).contDiffWithinAt

end F56

theorem conserve_of {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (h1 : ∀ y ∈ U, sqrtg g y = 1) {κ : ℝ} {J : Fin 4 → Fin 4 → Pt → ℝ}
    (hJ : ∀ σ μ, ∀ y ∈ U, J σ μ y = -(1 / κ) * div52a g σ μ y) {x : Pt} (hx : x ∈ U) (μ : Fin 4) :
    ∑ σ, pd (J σ μ) σ x = 0 := by
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => det_of_sqrtg (h1 y hy)
  have e : ∀ σ, pd (J σ μ) σ x = -(1 / κ) * pd (div52a g σ μ) σ x := fun σ => by
    rw [pd_congr_on hU (h := fun y => -(1 / κ) * div52a g σ μ y) (hJ σ μ) hx σ, pd_cmul]
  simp only [e, ← Finset.mul_sum, div_div52a hU hC3 hdet hx μ, lhs55_gauge hU hC3 hs h1 hx μ, mul_zero]

theorem eq56 : Eq56 := by
  intro U g hU hC3 hs h1 κ hκ T h52
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => det_of_sqrtg (h1 y hy)
  have hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U := fun μ ν => (hC3 μ ν).of_le (by norm_num)
  have h52a : ∀ y ∈ U, ∀ σ μ, div52a g σ μ y = -κ * (t49 g κ σ μ y + T σ μ y) := fun y hy =>
    ((eq52a.2 U g hU hC2 hdet y hy).2 κ T).1 (h52 y hy)
  have hJ : ∀ σ μ, ∀ y ∈ U, t49 g κ σ μ y + T σ μ y = -(1 / κ) * div52a g σ μ y := fun σ μ y hy => by
    rw [h52a y hy σ μ]; field_simp
  refine ⟨fun x hx μ => conserve_of hU hC3 hs h1 (J := fun σ μ y => t49 g κ σ μ y + T σ μ y) hJ hx μ,
    fun α σ => ?_⟩
  refine (((div52a_C1 hU hC3 hdet α σ).const_smul (-(1 / κ))).sub (t49_C1On hU hC3 hdet κ α σ)).congr fun y hy => ?_
  simp only [smul_eq_mul, ← hJ α σ y hy]
  ring

theorem eq49aTotal : Eq49aTotal := by
  intro U g κ T μ a b s₀ r hU hC3 hs h1 hκ hab hr hin h52
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => det_of_sqrtg (h1 y hy)
  have hc := eq56 U g hU hC3 hs h1 κ hκ T h52
  have hC : ∀ α, ContDiffOn ℝ 1 (fun z => t49 g κ α μ z + T α μ z) U := fun α =>
    (t49_C1On hU hC3 hdet κ α μ).add (hc.2 α μ)
  exact eq49a (fun α z => t49 g κ α μ z + T α μ z) U a b s₀ r hab hr hU hC hin
    (fun y hy => hc.1 _ (hin y hy s₀ ⟨by linarith, by linarith⟩) μ)

/-! ## The λ family -/

theorem div52a_lam (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ lam : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt)
    (σ μ : Fin 4) :
    rhs52lam g κ lam T σ μ y - 1 / 2 * (if σ = μ then 1 else 0) * ∑ l, rhs52lam g κ lam T l l y
      = -κ * (t49 g κ σ μ y + T σ μ y) + κ * (1 / 2 - lam) * (if σ = μ then 1 else 0) * laue T y := by
  simp only [rhs52lam, laue, Fin.sum_univ_four, ite_true]
  split_ifs <;> ring

theorem eqWhyHalf : EqWhyHalf := by
  refine ⟨fun U g hU hC3 hs h1 κ hκ lam T hL x hx μ => ?_, fun κ hκ => ⟨fun z σ μ => ?_, fun z => ?_⟩⟩
  · have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => det_of_sqrtg (h1 y hy)
    have hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U := fun μ ν => (hC3 μ ν).of_le (by norm_num)
    have hJ : ∀ σ μ, ∀ y ∈ U, t49 g κ σ μ y + T σ μ y - (1 / 2 - lam) * (if σ = μ then 1 else 0) * laue T y
        = -(1 / κ) * div52a g σ μ y := by
      intro σ μ y hy
      rw [div52a_eq hU hC2 hdet hy, hL y hy, Finset.sum_congr rfl fun l _ => hL y hy l l, div52a_lam]
      field_simp
      ring
    have hcons := conserve_of hU hC3 hs h1
      (J := fun σ μ y => t49 g κ σ μ y + T σ μ y - (1 / 2 - lam) * (if σ = μ then 1 else 0) * laue T y) hJ hx μ
    refine ⟨hcons, fun hT => ?_⟩
    have hdJ : ∀ σ, DifferentiableAt ℝ
        (fun y => t49 g κ σ μ y + T σ μ y - (1 / 2 - lam) * (if σ = μ then 1 else 0) * laue T y) x := fun σ =>
      ((((div52a_C1 hU hC3 hdet σ μ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).const_mul
        (-(1 / κ))).congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hx) (hJ σ μ))
    have e : ∀ σ, pd (fun z => t49 g κ σ μ z + T σ μ z) σ x
        = pd (fun y => t49 g κ σ μ y + T σ μ y - (1 / 2 - lam) * (if σ = μ then 1 else 0) * laue T y) σ x
          + (1 / 2 - lam) * (if σ = μ then 1 else 0) * pd (laue T) σ x := by
      intro σ
      have ef : (fun z => t49 g κ σ μ z + T σ μ z) = fun z =>
          (t49 g κ σ μ z + T σ μ z - (1 / 2 - lam) * (if σ = μ then 1 else 0) * laue T z)
            + (1 / 2 - lam) * (if σ = μ then 1 else 0) * laue T z := funext fun z => by ring
      rw [ef, pd_add (hdJ σ) (hT.const_mul _), pd_cmul]
    rw [Finset.sum_congr rfl fun σ _ => e σ, Finset.sum_add_distrib, hcons, zero_add]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [div51_flat]
    simp only [rhs52lam, t49_flat, laue, TQ, Fin.sum_univ_four, ite_true]
    split_ifs <;> ring
  · have e : ∀ σ, (fun w => t49 flatMetric κ σ 0 w + TQ σ 0 w) = fun w => (if σ = 0 then 1 / 4 else 0) * w 0 :=
      fun σ => funext fun w => by
        simp only [t49_flat, TQ, zero_add]; split_ifs <;> ring
    simp only [e, pd_cmul, pd_coord', Fin.sum_univ_four]
    norm_num


/-! ## Further lemmas

### The field diag(−e^{x₁}, −e^{−x₁}, −1, 1) -/

/-- A function of x₁ (Lean's x₀) alone: its ∂/∂x_a is F′ for a = 0 and 0 otherwise. -/
theorem pd_comp0 {F : ℝ → ℝ} {F' : ℝ} {x : Pt} (hF : HasDerivAt F F' (x 0)) (a : Fin 4) :
    pd (fun z : Pt => F (z 0)) a x = if a = 0 then F' else 0 := by
  have h : HasFDerivAt (fun z : Pt => F (z 0))
      (F' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    hF.comp_hasFDerivAt x (hasFDerivAt_apply 0 x)
  simp only [pd]
  rw [h.fderiv]
  by_cases ha : a = 0
  · subst ha; simp
  · simp [ha, Ne.symm ha]

theorem hasDerivAt_negexp (t : ℝ) : HasDerivAt (fun s => -Real.exp s) (-Real.exp t) t :=
  (Real.hasDerivAt_exp t).neg

theorem hasDerivAt_negexpneg (t : ℝ) : HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t := by
  have h : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * -1) t :=
    (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  convert h.neg using 1; ring

/-- The field g = diag(−e^{x₁}, −e^{−x₁}, −1, 1) (Lean's x₀): C^∞, symmetric, √−g = 1. -/
noncomputable def gR : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.diagonal ![-Real.exp (z 0), -Real.exp (-z 0), -1, 1]

theorem gR_inv (z : Pt) : (gR z)⁻¹ = Matrix.diagonal ![-Real.exp (-z 0), -Real.exp (z 0), -1, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [gR]
  rw [diagonal_mul_diagonal, ← diagonal_one]
  arith_congr
  funext i
  fin_cases i <;> simp [← Real.exp_add]

theorem gup_gR (z : Pt) (a b : Fin 4) :
    gup (gR z) a b = if b = a then ![-Real.exp (-z 0), -Real.exp (z 0), -1, 1] b else 0 := by
  rw [gup_apply, gR_inv, diagonal_apply]

theorem gR_det (z : Pt) : (gR z).det = -1 := by
  simp [gR, det_diagonal, Fin.prod_univ_four, ← Real.exp_add]

theorem sqrtg_gR (z : Pt) : sqrtg gR z = 1 := by
  simp [sqrtg, gR_det]

theorem gR_symm (z : Pt) (μ ν : Fin 4) : gR z μ ν = gR z ν μ := by
  simp only [gR, diagonal_apply]
  by_cases h : μ = ν
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem gR_smooth (μ ν : Fin 4) : ContDiff ℝ ∞ (fun z => gR z μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp [gR] <;> fun_prop

theorem gR_C3 (μ ν : Fin 4) : ContDiff ℝ 3 (fun z => gR z μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp [gR] <;> fun_prop

theorem pd_gR (l β δ : Fin 4) (z : Pt) :
    pd (fun w => gR w l β) δ z = if δ = 0 then
      (if l = 0 ∧ β = 0 then -Real.exp (z 0) else if l = 1 ∧ β = 1 then Real.exp (-z 0) else 0) else 0 := by
  by_cases hlb : l = β
  · subst hlb
    fin_cases l
    · show pd (fun w => gR w 0 0) δ z = _
      have e : (fun w => gR w 0 0) = fun w : Pt => (fun s => -Real.exp s) (w 0) := funext fun w => by simp [gR]
      rw [e, pd_comp0 (hasDerivAt_negexp (z 0))]; simp
    · show pd (fun w => gR w 1 1) δ z = _
      have e : (fun w => gR w 1 1) = fun w : Pt => (fun s => -Real.exp (-s)) (w 0) :=
        funext fun w => by simp [gR]
      rw [e, pd_comp0 (hasDerivAt_negexpneg (z 0))]; simp
    · show pd (fun w => gR w 2 2) δ z = _
      have e : (fun w => gR w 2 2) = fun _ : Pt => (-1 : ℝ) := funext fun w => by simp [gR]
      rw [e, pd_const]; simp
    · show pd (fun w => gR w 3 3) δ z = _
      have e : (fun w => gR w 3 3) = fun _ : Pt => (1 : ℝ) := funext fun w => by simp [gR]
      rw [e, pd_const]; simp
  · have e : (fun w => gR w l β) = fun _ : Pt => (0 : ℝ) := funext fun w => by
      simp [gR, diagonal_apply_ne _ hlb]
    rw [e, pd_const]
    have h1 : ¬(l = 0 ∧ β = 0) := fun h => hlb (h.1.trans h.2.symm)
    have h2 : ¬(l = 1 ∧ β = 1) := fun h => hlb (h.1.trans h.2.symm)
    simp [h1, h2]

/-- Γ^τ_{μν} of `gR`: −½ at (0, 0, 0), ½ at (0, 1, 1) and (1, 0, 1), −½ e^{−2x₁} at (1, 1, 0), else 0. -/
theorem gam_gR (μ ν τ : Fin 4) (z : Pt) :
    Gam45 gR μ ν τ z = if μ = 0 ∧ ν = 0 ∧ τ = 0 then -1 / 2
      else if (μ = 0 ∧ ν = 1 ∧ τ = 1) ∨ (μ = 1 ∧ ν = 0 ∧ τ = 1) then 1 / 2
      else if μ = 1 ∧ ν = 1 ∧ τ = 0 then -(1 / 2) * Real.exp (-z 0) ^ 2 else 0 := by
  simp only [Gam45, chr23, gup_gR, br, pd_gR, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp [Real.exp_neg] <;> field_simp

theorem pd_gupR (a b δ : Fin 4) (z : Pt) :
    pd (fun w => gup (gR w) a b) δ z = if δ = 0 then
      (if a = 0 ∧ b = 0 then Real.exp (-z 0) else if a = 1 ∧ b = 1 then -Real.exp (z 0) else 0) else 0 := by
  by_cases hab : b = a
  · subst hab
    fin_cases b
    · show pd (fun w => gup (gR w) 0 0) δ z = _
      have e : (fun w => gup (gR w) 0 0) = fun w : Pt => (fun s => -Real.exp (-s)) (w 0) :=
        funext fun w => by simp [gup_gR]
      rw [e, pd_comp0 (hasDerivAt_negexpneg (z 0))]; simp
    · show pd (fun w => gup (gR w) 1 1) δ z = _
      have e : (fun w => gup (gR w) 1 1) = fun w : Pt => (fun s => -Real.exp s) (w 0) :=
        funext fun w => by simp [gup_gR]
      rw [e, pd_comp0 (hasDerivAt_negexp (z 0))]; simp
    · show pd (fun w => gup (gR w) 2 2) δ z = _
      have e : (fun w => gup (gR w) 2 2) = fun _ : Pt => (-1 : ℝ) := funext fun w => by simp [gup_gR]
      rw [e, pd_const]; simp
    · show pd (fun w => gup (gR w) 3 3) δ z = _
      have e : (fun w => gup (gR w) 3 3) = fun _ : Pt => (1 : ℝ) := funext fun w => by simp [gup_gR]
      rw [e, pd_const]; simp
  · have e : (fun w => gup (gR w) a b) = fun _ : Pt => (0 : ℝ) := funext fun w => by
      simp [gup_gR, hab]
    rw [e, pd_const]
    have h1 : ¬(a = 0 ∧ b = 0) := fun h => hab (h.2.trans h.1.symm)
    have h2 : ¬(a = 1 ∧ b = 1) := fun h => hab (h.2.trans h.1.symm)
    simp [h1, h2]

theorem H47a_gR (z : Pt) : H47a gR z = 0 := by
  simp only [H47a, gup_gR, gam_gR, Fin.sum_univ_four]
  simp [Real.exp_neg]
  field_simp
  ring

theorem t49_gR (κ : ℝ) (α σ : Fin 4) (z : Pt) : t49 gR κ α σ z = 0 := by
  have h : ∑ μ, ∑ ν, gdu gR σ z μ ν * Gam45 gR μ ν α z = 0 := by
    simp only [gdu, pd_gupR, gam_gR, Fin.sum_univ_four]
    fin_cases α <;> fin_cases σ <;> simp [Real.exp_neg]
    field_simp
    simp
  simp [t49, h, H47a_gR]

/-- c · e^{k x₁} (Lean's x₀): its ∂/∂x_a. -/
theorem pd_cexp0 (c k : ℝ) (a : Fin 4) (x : Pt) :
    pd (fun z : Pt => c * Real.exp (k * z 0)) a x = if a = 0 then c * (k * Real.exp (k * x 0)) else 0 := by
  have h : HasDerivAt (fun s => c * Real.exp (k * s)) (c * (Real.exp (k * x 0) * (k * 1))) (x 0) :=
    (((hasDerivAt_id (x 0)).const_mul k).exp).const_mul c
  rw [pd_comp0 h]
  simp only [mul_one]
  split_ifs <;> ring

/-- The products g^{σβ} Γ^α_{μβ} of `gR` for β = σ, as c e^{k x₁}: the coefficient. -/
noncomputable def cR (σ μ α : Fin 4) : ℝ :=
  if σ = 0 ∧ μ = 0 ∧ α = 0 then 1 / 2 else if σ = 0 ∧ μ = 1 ∧ α = 1 then -1 / 2
  else if σ = 1 ∧ μ = 0 ∧ α = 1 then -1 / 2 else if σ = 1 ∧ μ = 1 ∧ α = 0 then 1 / 2 else 0

/-- The exponent k of the same products. -/
noncomputable def kR (σ μ α : Fin 4) : ℝ := if σ = 1 ∧ μ = 0 ∧ α = 1 then 1 else -1

theorem prod_gR (σ μ β α : Fin 4) :
    (fun z => gup (gR z) σ β * Gam45 gR μ β α z)
      = fun z : Pt => (if β = σ then cR σ μ α else 0) * Real.exp (kR σ μ α * z 0) := by
  funext z
  rw [gup_gR, gam_gR]
  by_cases hβ : β = σ
  · subst hβ
    fin_cases β <;> fin_cases μ <;> fin_cases α <;> simp [cR, kR, Real.exp_neg] <;> field_simp
  · simp [hβ]

theorem div51_gR (σ μ : Fin 4) (y : Pt) :
    div51 gR σ μ y = if σ = μ then (if σ = 0 ∨ σ = 1 then -(1 / 2) * Real.exp (-y 0) else 0) else 0 := by
  simp only [div51, prod_gR]
  simp only [pd_cexp0]
  simp only [ite_mul, zero_mul, ite_true, Fin.sum_univ_four]
  fin_cases σ <;> fin_cases μ <;> simp [cR, kR]

/-! ### (52) for `gR` with matter, and the λ family -/

/-- The matter of the field for the λ family: T^σ_μ = δ^σ_μ (a/(2κ) [σ ≤ 1] + λ a/(κ(1 − 4λ))), a = e^{−x₁}. At λ = ½ it
is diag(0, 0, −a/(2κ), −a/(2κ)). -/
noncomputable def TR (κ lam : ℝ) : Fin 4 → Fin 4 → Pt → ℝ := fun σ μ z =>
  if σ = μ then (if σ = 0 ∨ σ = 1 then Real.exp (-z 0) / (2 * κ) else 0)
    + lam * Real.exp (-z 0) / (κ * (1 - 4 * lam)) else 0

theorem laue_TR (κ lam : ℝ) (z : Pt) :
    laue (TR κ lam) z = 2 * (Real.exp (-z 0) / (2 * κ)) + 4 * (lam * Real.exp (-z 0) / (κ * (1 - 4 * lam))) := by
  simp only [laue, TR, Fin.sum_univ_four]
  simp
  ring

/-- For κ ≠ 0 and λ ≠ ¼, `gR` with `TR κ λ` satisfies the first row of the λ-system everywhere. -/
theorem lamSystem_gR {κ : ℝ} (hκ : κ ≠ 0) {lam : ℝ} (hl : 1 - 4 * lam ≠ 0) (y : Pt) (σ μ : Fin 4) :
    div51 gR σ μ y = rhs52lam gR κ lam (TR κ lam) σ μ y := by
  have hl' : 1 - lam * 4 ≠ 0 := fun h => hl (by linarith)
  rw [div51_gR]
  simp only [rhs52lam, t49_gR, laue_TR, Finset.sum_const_zero, zero_add, mul_zero, sub_zero]
  simp only [TR]
  by_cases h : σ = μ
  · subst h
    fin_cases σ
    · simp; field_simp; ring
    · simp; field_simp; ring
    · simp; field_simp; simp
    · simp; field_simp; simp
  · simp [h]

theorem div_TR_gR {κ : ℝ} (lam : ℝ) (x : Pt) :
    ∑ σ, pd (fun z => t49 gR κ σ 0 z + TR κ lam σ 0 z) σ x
      = -Real.exp (-x 0) * (1 / (2 * κ) + lam / (κ * (1 - 4 * lam))) := by
  have e : ∀ σ, (fun z => t49 gR κ σ 0 z + TR κ lam σ 0 z)
      = fun z : Pt => (if σ = 0 then 1 / (2 * κ) + lam / (κ * (1 - 4 * lam)) else 0) * Real.exp (-1 * z 0) := by
    intro σ
    funext z
    simp only [t49_gR, zero_add, TR]
    by_cases h : σ = 0
    · subst h; simp; ring
    · simp [h]
  simp only [e, pd_cexp0, Fin.sum_univ_four]
  simp
  ring

/-- Unprinted: within leg 32's λ family, λ = ½ is the only member for which the total energy t + T is conserved for
every solution (g C³, symmetric, √−g = 1, the first row of the λ-system, all on the whole space), for every κ ≠ 0. For λ
= ¼ the flat field (4) with `TQ` (`EqWhyHalf`), for every other λ ≠ ½ the field `gR` with `TR κ λ` is a solution whose
Σ_σ ∂(t + T)^σ_1/∂x_σ is −e^{−x₁}(1 − 2λ)/(2κ(1 − 4λ)) ≠ 0. -/
theorem eqWhyHalf_only_half {κ : ℝ} (hκ : κ ≠ 0) (lam : ℝ) :
    (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
      (∀ μ ν, ContDiff ℝ 3 (fun y => g y μ ν)) → (∀ y μ ν, g y μ ν = g y ν μ) → (∀ y, sqrtg g y = 1) →
      (∀ y σ μ, div51 g σ μ y = rhs52lam g κ lam T σ μ y) →
      ∀ x μ, ∑ σ, pd (fun z => t49 g κ σ μ z + T σ μ z) σ x = 0) ↔ lam = 1 / 2 := by
  constructor
  · intro hall
    by_contra hne
    by_cases hq : lam = 1 / 4
    · subst hq
      have h := hall flatMetric TQ (fun μ ν => by simp only [flatMetric]; exact contDiff_const)
        flat_symm sqrtg_flat (eqWhyHalf.2 κ hκ).1 0 0
      rw [(eqWhyHalf.2 κ hκ).2 0] at h
      norm_num at h
    · have hl : 1 - 4 * lam ≠ 0 := fun h => hq (by linarith)
      have hl' : 1 - lam * 4 ≠ 0 := fun h => hq (by linarith)
      have h := hall gR (TR κ lam) gR_C3 gR_symm sqrtg_gR (lamSystem_gR hκ hl) 0 0
      rw [div_TR_gR] at h
      have h2 : 1 / (2 * κ) + lam / (κ * (1 - 4 * lam)) = (1 - 2 * lam) / (2 * κ * (1 - 4 * lam)) := by
        field_simp; ring
      rw [h2] at h
      have h3 : (1 - 2 * lam) / (2 * κ * (1 - 4 * lam)) ≠ 0 :=
        div_ne_zero (fun h' => hne (by linarith)) (mul_ne_zero (mul_ne_zero two_ne_zero hκ) hl)
      exact mul_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne') h3 h
  · rintro rfl g T hC3 hs h1 hL x μ
    have h := ((eqWhyHalf.1 Set.univ g isOpen_univ (fun μ ν => (hC3 μ ν).contDiffOn) (fun y _ => hs y)
      (fun y _ => h1 y) κ hκ (1 / 2) T (fun y _ => hL y)) x (Set.mem_univ x) μ).1
    simpa using h

/-- `gR` with `TR κ ½` is a solution of (52) on the whole space with √−g = 1, whose matter is nonzero and not constant
(T^4_4 = −e^{−x₁}/(2κ)); so `Eq56` and `Eq49aTotal` have content beyond constant fields and zero matter. -/
theorem eq56_gR {κ : ℝ} (hκ : κ ≠ 0) :
    (∀ y σ μ, div51 gR σ μ y = rhs52 gR κ (TR κ (1 / 2)) σ μ y) ∧ (∀ y, sqrtg gR y = 1)
      ∧ ∀ y, TR κ (1 / 2) 3 3 y = -Real.exp (-y 0) / (2 * κ) := by
  refine ⟨fun y σ μ => ?_, sqrtg_gR, fun y => ?_⟩
  · rw [rhs52_eq]
    exact lamSystem_gR hκ (by norm_num) y σ μ
  · simp [TR]
    field_simp
    ring

/-- κ ≠ 0 is needed in `Eq56`. With κ = 0 the field (4) satisfies (52) for every T, `TQ` among them, and Σ_σ ∂(t +
T)^σ_1/∂x_σ = ¼. -/
theorem eq56_needs_kappa :
    (∀ y σ μ, div51 flatMetric σ μ y = rhs52 flatMetric 0 TQ σ μ y) ∧ (∀ y, sqrtg flatMetric y = 1)
      ∧ ∀ x, ∑ σ, pd (fun z => t49 flatMetric 0 σ 0 z + TQ σ 0 z) σ x = 1 / 4 := by
  refine ⟨fun y σ μ => ?_, sqrtg_flat, fun x => ?_⟩
  · rw [div51_flat]; simp [rhs52]
  · have e : ∀ σ, (fun w => t49 flatMetric 0 σ 0 w + TQ σ 0 w) = fun w => (if σ = 0 then 1 / 4 else 0) * w 0 :=
      fun σ => funext fun w => by
        simp only [t49_flat, TQ, zero_add]; split_ifs <;> ring
    simp only [e, pd_cmul, pd_coord', Fin.sum_univ_four]
    norm_num

end Einstein1916.Grundlage
