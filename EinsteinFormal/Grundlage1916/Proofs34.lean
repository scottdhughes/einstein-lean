import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs33
import EinsteinFormal.Grundlage1916.Statements34

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 18, leg 34

The seven Props of `Statements34.lean`.

* g_{μν} ∂g^{μν}/∂x_σ = −g^{μν} ∂g_{μν}/∂x_σ (leg 27's `g_dgup`; `gdg_eq`), so det g times it is −∂g/∂x_σ by Jacobi's
  formula (leg 27's `pd_det`; `vanish_i`) and it is 0 where √−g = 1 on an open set (leg 33's `trace_dg_zero`;
  `vanish_ii`); −1 at σ = 4 for leg 33's `gE` (`gdg_gE`, `eqVanish809`).
* The unnumbered row: leg 31's `eq49` gives the divergence of t^α_σ as −(1/2κ) ∂g^{μν}/∂x_σ times the left side of the
  first row of (47); (53) replaces that by −κ(T_{μν} − ½ g_{μν} T), which leaves ½ ∂g^{μν}/∂x_σ T_{μν} −
  ¼ T g_{μν} ∂g^{μν}/∂x_σ (`row_general`), and the last term is 0 where √−g = 1 on U (`eqRow809`).
* (57): leg 32's `eq53` carries (53) on U to (52) on U, leg 33's `eq56` gives the conservation of t + T and T C¹ on U;
  the derivative of the sum splits (leg 33's `t49_C1On`), and the row gives the second term (`eq57`).
* The divergence (41): where g is symmetric near the point, Σ g^{sα} ∂g_{τα}/∂x_s = Σ g^{sα} ∂g_{sτ}/∂x_α
  (`trace_swap`), so Σ_s {sτ, s} = ½ g^{sα} ∂g_{sα}/∂x_τ, 0 where √−g = 1 on U (`chr_trace`); the contraction of (39)
  for A_μ^σ = T^σ_μ is then ∂T_μ^σ/∂x_σ minus the right side of (57a), the symmetry of {σμ, τ} in its lower indices
  (leg 26's `chr23_symm`) matching the print's −Γ^α_{σβ} T_α^β (`div41_i`). By (31) (leg 27's `dgup_symm`) and
  g^{νβ} g_{aν} = δ, ∂g^{μν}/∂x_σ T_{μν} = −∂g_{αβ}/∂x_σ T^{βα} (`dgT_eq`); the bracket [σβ, λ] summed against a
  symmetric T^{βλ} keeps only ½ ∂g_{βλ}/∂x_σ, so ½ ∂g^{μν}/∂x_σ T_{μν} is minus the right side of (57a) (`half_dgT`).
  With leg 33's `gE` and the constant array δ^α_σ (`Tup_gE_Tid`, `div41_gE_Tid`, `divT_const`, `dgT_gE_Tid`):
  `eq57Div`; with `gN`, definitionally leg 33's `gR` (`gN_eq`), and `TA` through leg 33's `gup_gR`, `pd_gupR`,
  `gam_gR`: `eq57a`.
* "nur dann": ∂g_{μν}/∂x_σ = [μσ, ν] + [νσ, μ] where g is symmetric near the point (`pd_g_br`); [μν, λ] = g_{λτ}
  {μν, τ} (`br_lower`); ∂g^{μν}/∂x_σ is symmetric in μ, ν (`gdu_symm`); a constant array with prescribed T_{μν} at the
  point (`Tof`, `Tlow_Tof`) tests each component of ∂g^{μν}/∂x_σ (`onlyConst_i`); ∂g^{μν} = 0 ⟺ ∂g_{μν} = 0 (leg 27's
  `dg_symm`, `dgup_symm`) ⟺ Γ = 0 (`onlyConst_ii`). `TN κ` is leg 33's `TR κ ½` (`TN_eq`), so (53) for `gN` comes
  from leg 33's `eq56_gR` and leg 32's `eq53`; its divergence is 0 (`divT_TN`, `eqOnlyConst810`).
* The field `gW`: its components and those of g^{μν} as c e^{k x₁} (`cW`, `kW`, `kWu`, `gW_ce`, `gupW_ce`) with their
  derivatives through leg 33's `pd_cexp0` (`pd_gW`, `pd_gupW`); its inverse, determinant −1, √−g = 1, symmetry and
  smoothness (`gW_inv`, `gup_gW`, `gW_det`, `sqrtg_gW`, `gW_symm`, `gW_smooth`, `gW_C2`); its seven nonzero Γ^τ_{μν}
  as c e^{k x₁} (`cG`, `kG`, `gam_gW`; e^{2x₁} and e^{3x₁} as powers of e^{x₁}, `exp2`, `exp3`) and their derivatives
  (`pd_gamW`); the left side of (53), diag(3/2, −½, e^{−3x₁}, 0), and its right side for `TW κ`, the same
  (`row47_gW`, `rhs53_gW`); ∂g^{μν}/∂x₁ T_{μν} = e^{−x₁}/κ (`dgT_gW`) and ∂T_1^α/∂x_α = −e^{−x₁}/(2κ) (`divT_TW`);
  the left side of the row as printed through `eqRow809` (`eqRow809Printed`).
* Further lemmas: κ ≠ 0 needed in (57), the field (4) with κ = 0 and leg 33's `TQ` (`eq57_needs_kappa`); "wenn die
  g^{μν} konstant sind" on an open, preconnected region, through Mathlib's `IsOpen.is_const_of_fderiv_eq_zero` and the
  four partials (`fderiv_zero_of_pd`, `onlyConst_region`); the symmetry of g near the point needed for the first
  equivalence of `EqOnlyConst810`, the field (4) plus x₁ J with J antisymmetric, through leg 27's `dgup`, which needs no
  symmetry (`Jm`, `gJ`, `gJ_ce`, `gJ_zero`, `gJ_smooth`, `pd_gJ`, `gJ_det0`, `gdu_gJ0`, `eqOnlyConst_needs_local_symm`).
-/

open Einstein1915.Nov4 (Pt pd pd2 br pd_eq_of_eventuallyEq pd_add pd_sub pd_neg pd_sum pd_const
  differentiableAt_pd pd2_comm)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

/-! ## g_{μν} ∂g^{μν}/∂x_σ: Jacobi's formula -/

/-- g_{μν} ∂g^{μν}/∂x_σ = −g^{μν} ∂g_{μν}/∂x_σ where g is differentiable with det g ≠ 0 (leg 27's `g_dgup`). -/
theorem gdg_eq {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt}
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0) (σ : Fin 4) :
    gdg g σ x = -∑ μ, ∑ ν, gup (g x) μ ν * pd (fun z => g z μ ν) σ x :=
  g_dgup hg hd (Pi.single σ 1)

theorem vanish_i {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt}
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0) (σ : Fin 4) :
    (g x).det * gdg g σ x = -pd (fun z => (g z).det) σ x := by
  rw [gdg_eq hg hd, pd_det hg hd]
  ring

theorem vanish_ii {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (h1 : ∀ y ∈ U, sqrtg g y = 1) {x : Pt} (hx : x ∈ U)
    (σ : Fin 4) : gdg g σ x = 0 := by
  rw [gdg_eq (fun a b => ((hC1 a b).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
    (det_of_sqrtg (h1 x hx)), trace_dg_zero hU hC1 h1 hx σ, neg_zero]

theorem gdg_gE (z : Pt) : gdg gE 3 z = -1 := by
  have hd : (gE z).det ≠ 0 := by rw [gE_det]; exact neg_ne_zero.mpr (Real.exp_pos _).ne'
  rw [gdg_eq (fun a b => (gE_smooth a b).differentiable (by simp) z) hd]
  simp only [gup_gE, pd_gE, Fin.sum_univ_four]
  simp [← Real.exp_add]

theorem eqVanish809 : EqVanish809 :=
  ⟨fun _ _ hg hd σ => vanish_i hg hd σ, fun _ _ hU hC1 h1 _ hx σ => vanish_ii hU hC1 h1 hx σ, gdg_gE⟩

/-! ## The unnumbered row: the route of § 15 with (53) -/

theorem row_general {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {κ : ℝ} (hκ : κ ≠ 0) {T : Fin 4 → Fin 4 → Pt → ℝ} {x : Pt}
    (h53 : ∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x) (σ : Fin 4) :
    -(1 / (2 * κ)) * ∑ μ, ∑ ν, gdu g σ x μ ν * row47 g x μ ν
      = 1 / 2 * dgT g T σ x - 1 / 4 * laue T x * gdg g σ x := by
  have e : ∑ μ, ∑ ν, gdu g σ x μ ν * row47 g x μ ν
      = -κ * dgT g T σ x + κ / 2 * laue T x * gdg g σ x := by
    have e1 : ∀ μ ν, gdu g σ x μ ν * row47 g x μ ν
        = -κ * (gdu g σ x μ ν * Tlow g T μ ν x) + κ / 2 * laue T x * (g x μ ν * gdu g σ x μ ν) := by
      intro μ ν; rw [h53 μ ν, rhs53]; ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, dgT, gdg]
  rw [e]
  field_simp
  ring

theorem eqRow809 : EqRow809 := by
  intro U g hU hC2 hs hdet κ hκ T x hx h53
  have hrow : ∀ σ, ∑ α, pd (t49 g κ α σ) α x = 1 / 2 * dgT g T σ x - 1 / 4 * laue T x * gdg g σ x := fun σ => by
    rw [(eq49 U g hU hC2 hs hdet κ hκ x hx).2.1 σ, row_general hκ h53 σ]
  refine ⟨hrow, fun h1 σ => ?_⟩
  have h0 := vanish_ii hU (fun μ ν => (hC2 μ ν).of_le (by norm_num)) h1 hx σ
  rw [hrow σ, h0]
  refine ⟨by ring, ?_⟩
  constructor <;> intro h <;> linarith

/-! ## (57) -/

theorem eq57 : Eq57 := by
  intro U g hU hC3 hs h1 κ hκ T h53
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => det_of_sqrtg (h1 y hy)
  have hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U := fun μ ν => (hC3 μ ν).of_le (by norm_num)
  have h52 : ∀ y ∈ U, ∀ σ μ, div51 g σ μ y = rhs52 g κ T σ μ y := fun y hy =>
    (eq53.1 U g hU hC2 hs hdet κ hκ T y hy).2 (h53 y hy)
  obtain ⟨hcons, hT⟩ := eq56 U g hU hC3 hs h1 κ hκ T h52
  refine ⟨hT, fun x hx σ => ?_⟩
  have hrow := ((eqRow809 U g hU hC2 hs hdet κ hκ T x hx (h53 x hx)).2 h1 σ).1
  have hsplit : ∑ α, pd (fun z => t49 g κ α σ z + T α σ z) α x
      = ∑ α, pd (t49 g κ α σ) α x + divT T σ x := by
    rw [divT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => pd_add ?_ ?_ α
    · exact ((t49_C1On hU hC3 hdet κ α σ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    · exact ((hT α σ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hc := hcons x hx σ
  rw [hsplit, hrow] at hc
  exact ⟨by linarith, hrow.symm⟩

/-! ## (57a) and the divergence (41) -/

section Div

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt}

/-- Where g is symmetric near y: Σ_s Σ_α g^{sα} ∂g_{τα}/∂x_s = Σ_s Σ_α g^{sα} ∂g_{sτ}/∂x_α. -/
theorem trace_swap (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (τ : Fin 4) :
    ∑ s, ∑ α, gup (g y) s α * pd (fun w => g w τ α) s y = ∑ s, ∑ α, gup (g y) s α * pd (fun w => g w s τ) α y := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [gup_symm (g y) (hs y hy) a b, pd_symm hU hy hs τ b a]

/-- The contraction Σ_s {sτ, s} is ½ g^{sα} ∂g_{sα}/∂x_τ where g is symmetric near y; 0 where √−g = 1 on U. -/
theorem chr_trace (hU : IsOpen U) (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (h1 : ∀ z ∈ U, sqrtg g z = 1) (hy : y ∈ U) (τ : Fin 4) :
    ∑ s, chr23 g s τ s y = 0 := by
  have e : ∑ s, chr23 g s τ s y
      = 1 / 2 * ∑ s, ∑ α, gup (g y) s α * pd (fun w => g w s α) τ y
        + 1 / 2 * (∑ s, ∑ α, gup (g y) s α * pd (fun w => g w τ α) s y
          - ∑ s, ∑ α, gup (g y) s α * pd (fun w => g w s τ) α y) := by
    simp only [chr23, br, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun α _ => ?_
    ring
  rw [e, trace_swap hU hy hs τ, trace_dg_zero hU hC1 h1 hy τ]
  ring

theorem div41_i (hU : IsOpen U) (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (h1 : ∀ z ∈ U, sqrtg g z = 1) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (hy : y ∈ U) (σ : Fin 4) : div41T g T σ y = divT T σ y - rhs57a g T σ y := by
  have e3 : ∑ s, ∑ τ, chr23 g s τ s y * T τ σ y = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, chr_trace hU hC1 hs h1 hy, zero_mul, Finset.sum_const_zero]
  have e2 : ∑ s, ∑ τ, chr23 g s σ τ y * T s τ y = rhs57a g T σ y := by
    simp only [rhs57a, Gam45, neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun s _ => ?_
    rw [chr23_symm hU hy hs s σ τ]
  have e : div41T g T σ y = divT T σ y - ∑ s, ∑ τ, chr23 g s σ τ y * T s τ y
      + ∑ s, ∑ τ, chr23 g s τ s y * T τ σ y := by
    simp only [div41T, ext39, Matrix.of_apply, divT, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e, e2, e3, add_zero]

/-- ½ ∂g^{μν}/∂x_σ T_{μν} = −½ ∂g_{αβ}/∂x_σ T^{βα} where g is symmetric near y with det g ≠ 0 (leg 27's (31)). -/
theorem dgT_eq (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (σ : Fin 4) : dgT g T σ y = -∑ α, ∑ β, pd (fun z => g z α β) σ y * Tup g T β α y := by
  have hgu : ∀ μ ν, gdu g σ y μ ν = -∑ α, ∑ β, gup (g y) μ α * gup (g y) ν β * pd (fun z => g z α β) σ y :=
    fun μ ν => dgup_symm hU hy hs hg hd (Pi.single σ 1) μ ν
  have hk : ∀ β a, ∑ ν, gup (g y) ν β * g y a ν = if β = a then 1 else 0 := fun β a => by
    rw [← gup_g _ hd β a]
    exact Finset.sum_congr rfl fun ν _ => by rw [hs y hy a ν]
  have inner : ∀ α β, ∑ μ, ∑ ν, gup (g y) μ α * gup (g y) ν β * Tlow g T μ ν y = Tup g T β α y := by
    intro α β
    have e : ∀ μ, ∑ ν, gup (g y) μ α * gup (g y) ν β * Tlow g T μ ν y = gup (g y) μ α * T β μ y := by
      intro μ
      have e1 : ∑ ν, gup (g y) μ α * gup (g y) ν β * Tlow g T μ ν y
          = ∑ a, gup (g y) μ α * T a μ y * ∑ ν, gup (g y) ν β * g y a ν := by
        simp only [Tlow, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [e1]
      simp only [hk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun μ _ => e μ, Tup]
  have e2 : dgT g T σ y = -∑ α, ∑ β, pd (fun z => g z α β) σ y
      * ∑ μ, ∑ ν, gup (g y) μ α * gup (g y) ν β * Tlow g T μ ν y := by
    simp only [dgT, hgu, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    arith_congr
    sum4_ring
  simp only [e2, inner]

/-- (57) ⟺ (57a): ½ ∂g^{μν}/∂x_σ T_{μν} = Γ^α_{σβ} T_α^β where g is symmetric near y with det g ≠ 0 and T^{αβ} is
symmetric at y. -/
theorem half_dgT (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (hT : ∀ α β, Tup g T α β y = Tup g T β α y) (σ : Fin 4) : 1 / 2 * dgT g T σ y = -rhs57a g T σ y := by
  have hr : -rhs57a g T σ y = -∑ β, ∑ l, br g σ β l y * Tup g T β l y := by
    simp only [rhs57a, Gam45, chr23, Tup, neg_neg, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    arith_congr
    sum3_ring
  have e' : ∑ β, ∑ l, pd (fun w => g w σ l) β y * Tup g T β l y
      = ∑ β, ∑ l, pd (fun w => g w σ β) l y * Tup g T β l y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hT b a]
  have hb : ∑ β, ∑ l, br g σ β l y * Tup g T β l y
      = 1 / 2 * ∑ β, ∑ l, pd (fun w => g w β l) σ y * Tup g T β l y
        + 1 / 2 * (∑ β, ∑ l, pd (fun w => g w σ l) β y * Tup g T β l y
          - ∑ β, ∑ l, pd (fun w => g w σ β) l y * Tup g T β l y) := by
    simp only [br, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hr, hb, e', dgT_eq hU hy hs hg hd T σ]
  have hsw : ∑ α, ∑ β, pd (fun z => g z α β) σ y * Tup g T β α y
      = ∑ α, ∑ β, pd (fun z => g z α β) σ y * Tup g T α β y :=
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hT β α]
  rw [hsw]
  ring

/-- ∂g_{μν}/∂x_σ = [μσ, ν] + [νσ, μ] where g is symmetric near y. -/
theorem pd_g_br (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (μ ν σ : Fin 4) :
    pd (fun z => g z μ ν) σ y = br g μ σ ν y + br g ν σ μ y := by
  simp only [br]
  rw [pd_symm hU hy hs ν μ σ, pd_symm hU hy hs σ μ ν, pd_symm hU hy hs ν σ μ]
  ring

/-- [μν, λ] = g_{λτ} Γ-symbol {μν, τ} where g is symmetric at y with det g ≠ 0. -/
theorem br_lower (hsy : ∀ μ ν, g y μ ν = g y ν μ) (hd : (g y).det ≠ 0) (μ ν l : Fin 4) :
    br g μ ν l y = ∑ τ, g y l τ * chr23 g μ ν τ y := by
  have e : ∑ τ, g y l τ * chr23 g μ ν τ y = ∑ α, br g μ ν α y * ∑ τ, g y l τ * gup (g y) α τ := by
    simp only [chr23, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [gup_symm (g y) hsy τ α]
    ring
  rw [e]
  simp only [g_gup _ hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem gdu_symm (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (σ μ ν : Fin 4) :
    gdu g σ y μ ν = gdu g σ y ν μ :=
  pd_eq_of_eventuallyEq (ev_gup_symm hU hy hs μ ν) σ

/-- The constant array with T_{μν} = S_{μν} at y, for g symmetric at y with det g ≠ 0: T^α_σ = g^{ρα} S_{σρ}. -/
noncomputable def Tof (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (S : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Pt → ℝ :=
  fun α σ _ => ∑ ρ, gup (g y) ρ α * S σ ρ

theorem Tlow_Tof (hsy : ∀ μ ν, g y μ ν = g y ν μ) (hd : (g y).det ≠ 0) (S : Fin 4 → Fin 4 → ℝ) (σ τ : Fin 4) :
    Tlow g (Tof g y S) σ τ y = S σ τ := by
  have e : Tlow g (Tof g y S) σ τ y = ∑ ρ, S σ ρ * ∑ α, g y τ α * gup (g y) ρ α := by
    simp only [Tlow, Tof, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun α _ => ?_
    rw [hsy α τ]
    ring
  rw [e]
  simp only [g_gup _ hd, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq]

theorem onlyConst_i (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hd : (g y).det ≠ 0) :
    (∀ σ (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ μ ν, Tlow g T μ ν y = Tlow g T ν μ y) → dgT g T σ y = 0)
      ↔ ∀ σ μ ν, gdu g σ y μ ν = 0 := by
  constructor
  · intro h σ μ ν
    let S : Fin 4 → Fin 4 → ℝ := fun a b => (if a = μ ∧ b = ν then 1 else 0) + (if b = μ ∧ a = ν then 1 else 0)
    have hS : ∀ a b, S a b = S b a := fun a b => add_comm _ _
    have hT := h σ (Tof g y S) fun a b => by
      rw [Tlow_Tof (hs y hy) hd, Tlow_Tof (hs y hy) hd, hS]
    have e : dgT g (Tof g y S) σ y = gdu g σ y μ ν + gdu g σ y ν μ := by
      simp only [dgT, Tlow_Tof (hs y hy) hd, S, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
      simp [ite_and, Finset.sum_ite_eq']
    rw [e, gdu_symm hU hy hs σ ν μ] at hT
    linarith
  · intro h σ T _
    simp [dgT, h]

theorem onlyConst_ii (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) :
    (∀ σ μ ν, gdu g σ y μ ν = 0) ↔ ∀ μ ν τ, Gam45 g μ ν τ y = 0 := by
  constructor
  · intro h μ ν τ
    have hdg : ∀ a b c, pd (fun z => g z a b) c y = 0 := fun a b c => by
      have e := dg_symm hU hy hs hg hd (Pi.single c 1) a b
      have h0 : ∀ α β, fderiv ℝ (fun z => gup (g z) α β) y (Pi.single c 1) = 0 := fun α β => h c α β
      simp only [h0, mul_zero, Finset.sum_const_zero, neg_zero] at e
      exact e
    simp [Gam45, chr23, br, hdg]
  · intro h σ μ ν
    have hc : ∀ a b c, chr23 g a b c y = 0 := fun a b c => by
      have := h a b c; simp only [Gam45, neg_eq_zero] at this; exact this
    have hb : ∀ a b c, br g a b c y = 0 := fun a b c => by
      rw [br_lower (hs y hy) hd]; simp [hc]
    have hdg : ∀ a b c, pd (fun z => g z a b) c y = 0 := fun a b c => by
      rw [pd_g_br hU hy hs, hb, hb, add_zero]
    have hf : ∀ α β, fderiv ℝ (fun z => g z α β) y (Pi.single σ 1) = 0 := fun α β => hdg α β σ
    show fderiv ℝ (fun z => gup (g z) μ ν) y (Pi.single σ 1) = 0
    rw [dgup_symm hU hy hs hg hd]
    simp only [hf, mul_zero, Finset.sum_const_zero, neg_zero]

end Div

/-! ## The witnesses `gE` with `Tid`, `gN` (leg 33's `gR`) with `TA` and `TN` -/

theorem Tup_gE_Tid (z : Pt) (α β : Fin 4) : Tup gE Tid α β z = gup (gE z) α β := by
  simp [Tup, Tid]

theorem div41_gE_Tid (z : Pt) (σ : Fin 4) : div41T gE Tid σ z = 0 := by
  simp [div41T, ext39, Tid, pd_const]

theorem divT_const (T : Fin 4 → Fin 4 → Pt → ℝ) (hT : ∀ α σ z w, T α σ z = T α σ w) (σ : Fin 4) (z : Pt) :
    divT T σ z = 0 := by
  have e : ∀ α, T α σ = fun _ => T α σ 0 := fun α => funext fun w => hT α σ w 0
  simp only [divT]
  exact Finset.sum_eq_zero fun α _ => by rw [e α, pd_const]

theorem dgT_gE_Tid (z : Pt) : dgT gE Tid 3 z = -1 := by
  have e : dgT gE Tid 3 z = gdg gE 3 z := by
    simp only [dgT, gdg, Tlow, Tid, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [e, gdg_gE]

theorem eq57Div : Eq57Div := by
  refine ⟨fun U g T hU hC1 hs h1 x hx hT σ => ?_, fun z α β => ?_, div41_gE_Tid, fun z => ?_⟩
  · have hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x := fun μ ν =>
      ((hC1 μ ν).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    rw [div41_i hU hC1 hs h1 T hx σ, half_dgT hU hx hs hg (det_of_sqrtg (h1 x hx)) T hT σ]
    ring
  · rw [Tup_gE_Tid, Tup_gE_Tid, gup_symm (gE z) (gE_symm z)]
  · rw [divT_const Tid (fun _ _ _ _ => rfl), dgT_gE_Tid]
    ring

theorem gN_eq : gN = gR := rfl

theorem eq57a : Eq57a := by
  refine ⟨fun U g T hU hC1 hs h1 x hx σ => div41_i hU hC1 hs h1 T hx σ,
    fun U g T x hU hx hs hg hd hT σ => half_dgT hU hx hs hg hd T hT σ, fun z => ?_, fun z => ?_⟩
  · rw [gN_eq]
    simp [Tup, TA, gup_gR]
  · have hd : divT TA 1 z = 0 := divT_const TA (fun _ _ _ _ => rfl) 1 z
    have hX : dgT gN TA 1 z = 0 := by
      rw [gN_eq]
      simp [dgT, gdu, pd_gupR]
    refine ⟨by rw [hd, hX]; ring, hd, ?_⟩
    rw [gN_eq]
    simp [rhs57a, TA, gam_gR, Fin.sum_univ_four]
    norm_num

theorem TN_eq (κ : ℝ) : TN κ = TR κ (1 / 2) := by
  funext α σ z
  by_cases h : α = σ
  · subst h
    fin_cases α <;> simp [TN, TR] <;> ring
  · simp [TN, TR, h]

theorem divT_TN (κ : ℝ) (σ : Fin 4) (z : Pt) : divT (TN κ) σ z = 0 := by
  have e : ∀ α, TN κ α σ
      = fun w : Pt => ((if α = σ then ![0, 0, -1 / 2, -1 / 2] α else 0) / κ) * Real.exp (-1 * w 0) := by
    intro α; funext w
    simp only [TN]
    split_ifs <;> ring_nf
  simp only [divT, e, pd_cexp0, Fin.sum_univ_four]
  simp

theorem eqOnlyConst810 : EqOnlyConst810 := by
  refine ⟨fun U g x hU hx hs hg hd => ⟨onlyConst_i hU hx hs hd, onlyConst_ii hU hx hs hg hd,
    fun σ h T => ?_⟩, fun κ hκ => ?_⟩
  · have : dgT g T σ x = 0 := by simp [dgT, h]
    rw [this]; ring
  · have hdet : ∀ y ∈ (Set.univ : Set Pt), (gR y).det ≠ 0 := fun y _ => by rw [gR_det]; norm_num
    have h53 : ∀ z μ ν, row47 gN z μ ν = rhs53 gN κ (TN κ) μ ν z := fun z => by
      rw [gN_eq, TN_eq]
      exact (eq53.1 Set.univ gR isOpen_univ (fun μ ν => ((gR_C3 μ ν).of_le (by norm_num)).contDiffOn)
        (fun y _ => gR_symm y) hdet κ hκ (TR κ (1 / 2)) z (Set.mem_univ z)).1 fun σ μ => (eq56_gR hκ).1 z σ μ
    refine ⟨gR_smooth, gR_symm, h53, sqrtg_gR, fun z => ?_, fun z => ?_, fun z σ => divT_TN κ σ z⟩
    · rw [gN_eq]; simp [gdu, pd_gupR]
    · simp [TN]; ring

/-! ## The witness `gW` with `TW` -/

theorem exp2 (t : ℝ) : Real.exp (2 * t) = Real.exp t ^ 2 := by
  rw [← Real.exp_nat_mul]; norm_num

theorem exp3 (t : ℝ) : Real.exp (3 * t) = Real.exp t ^ 3 := by
  rw [← Real.exp_nat_mul]; norm_num

/-- g_{lβ} of `gW` as c e^{k x₁}: the coefficient. -/
noncomputable def cW (l β : Fin 4) : ℝ := if l = β then ![-1, -1, -1, 1] l else 0

/-- The exponent of g_{ll} of `gW`. -/
noncomputable def kW (l : Fin 4) : ℝ := ![1, 1, -2, 0] l

/-- The exponent of g^{ll} of `gW`. -/
noncomputable def kWu (l : Fin 4) : ℝ := ![-1, -1, 2, 0] l

theorem gW_ce (l β : Fin 4) : (fun w => gW w l β) = fun w : Pt => cW l β * Real.exp (kW l * w 0) := by
  funext w
  by_cases h : l = β
  · subst h; fin_cases l <;> simp [gW, cW, kW]
  · simp [gW, cW, h]

theorem pd_gW (l β δ : Fin 4) (z : Pt) :
    pd (fun w => gW w l β) δ z = if δ = 0 then cW l β * (kW l * Real.exp (kW l * z 0)) else 0 := by
  rw [gW_ce, pd_cexp0]

theorem gW_inv (z : Pt) :
    (gW z)⁻¹ = Matrix.diagonal ![-Real.exp (-z 0), -Real.exp (-z 0), -Real.exp (2 * z 0), 1] := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [gW]
  rw [diagonal_mul_diagonal, ← diagonal_one]
  arith_congr
  funext i
  fin_cases i <;> simp [← Real.exp_add]

theorem gup_gW (z : Pt) (a b : Fin 4) :
    gup (gW z) a b = if b = a then ![-Real.exp (-z 0), -Real.exp (-z 0), -Real.exp (2 * z 0), 1] b else 0 := by
  rw [gup_apply, gW_inv, diagonal_apply]

theorem gupW_ce (a b : Fin 4) : (fun w => gup (gW w) a b) = fun w : Pt => cW a b * Real.exp (kWu a * w 0) := by
  funext w
  rw [gup_gW]
  by_cases h : a = b
  · subst h; fin_cases a <;> simp [cW, kWu]
  · simp [cW, h, Ne.symm h]

theorem pd_gupW (a b δ : Fin 4) (z : Pt) :
    pd (fun w => gup (gW w) a b) δ z = if δ = 0 then cW a b * (kWu a * Real.exp (kWu a * z 0)) else 0 := by
  rw [gupW_ce, pd_cexp0]

theorem gW_det (z : Pt) : (gW z).det = -1 := by
  simp [gW, det_diagonal, Fin.prod_univ_four, ← Real.exp_add]
  ring

theorem sqrtg_gW (z : Pt) : sqrtg gW z = 1 := by
  simp [sqrtg, gW_det]

theorem gW_symm (z : Pt) (μ ν : Fin 4) : gW z μ ν = gW z ν μ := by
  simp only [gW, diagonal_apply]
  by_cases h : μ = ν
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem gW_smooth (μ ν : Fin 4) : ContDiff ℝ ∞ (fun z => gW z μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp [gW] <;> fun_prop

theorem gW_C2 (μ ν : Fin 4) : ContDiff ℝ 2 (fun z => gW z μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp [gW] <;> fun_prop

/-- Γ^τ_{μν} of `gW` as c e^{k x₁}: the coefficient. -/
noncomputable def cG (μ ν τ : Fin 4) : ℝ :=
  if μ = 0 ∧ ν = 0 ∧ τ = 0 then -1 / 2
  else if (μ = 0 ∧ ν = 1 ∧ τ = 1) ∨ (μ = 1 ∧ ν = 0 ∧ τ = 1) then -1 / 2
  else if (μ = 0 ∧ ν = 2 ∧ τ = 2) ∨ (μ = 2 ∧ ν = 0 ∧ τ = 2) then 1
  else if μ = 1 ∧ ν = 1 ∧ τ = 0 then 1 / 2
  else if μ = 2 ∧ ν = 2 ∧ τ = 0 then -1 else 0

/-- The exponent. -/
noncomputable def kG (μ ν τ : Fin 4) : ℝ := if μ = 2 ∧ ν = 2 ∧ τ = 0 then -3 else 0

theorem gam_gW (μ ν τ : Fin 4) (z : Pt) : Gam45 gW μ ν τ z = cG μ ν τ * Real.exp (kG μ ν τ * z 0) := by
  simp only [Gam45, chr23, gup_gW, br, pd_gW, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp [cG, kG, cW, kW, Real.exp_neg, exp2, exp3] <;>
    field_simp

theorem pd_gamW (μ ν α : Fin 4) (z : Pt) :
    pd (fun w => Gam45 gW μ ν α w) α z = if α = 0 then cG μ ν 0 * (kG μ ν 0 * Real.exp (kG μ ν 0 * z 0)) else 0 := by
  rw [show (fun w => Gam45 gW μ ν α w) = fun w : Pt => cG μ ν α * Real.exp (kG μ ν α * w 0) from
    funext fun w => gam_gW μ ν α w, pd_cexp0]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- The left side of the first row of (53) for `gW`: diag(3/2, −½, e^{−3x₁}, 0). -/
theorem row47_gW (z : Pt) (μ ν : Fin 4) :
    row47 gW z μ ν = if μ = ν then ![3 / 2, -1 / 2, Real.exp (-3 * z 0), 0] μ else 0 := by
  simp only [row47, pd_gamW]
  simp only [gam_gW, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [cG, kG, Real.exp_neg, exp3] <;> field_simp <;> ring

theorem rhs53_gW (κ : ℝ) (hκ : κ ≠ 0) (z : Pt) (μ ν : Fin 4) :
    rhs53 gW κ (TW κ) μ ν z = if μ = ν then ![3 / 2, -1 / 2, Real.exp (-3 * z 0), 0] μ else 0 := by
  simp only [rhs53, Tlow, laue, TW, gW, diagonal_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [Real.exp_neg, exp2, exp3] <;> field_simp <;> first | ring1 | norm_num

theorem dgT_gW (κ : ℝ) (z : Pt) : dgT gW (TW κ) 0 z = Real.exp (-z 0) / κ := by
  simp only [dgT, gdu, pd_gupW]
  simp only [Tlow, TW, gW, diagonal_apply, Fin.sum_univ_four]
  simp [cW, kWu, Real.exp_neg, exp2]
  field_simp
  ring

theorem divT_TW (κ : ℝ) (z : Pt) : divT (TW κ) 0 z = -Real.exp (-z 0) / (2 * κ) := by
  have e : ∀ α, TW κ α 0
      = fun w : Pt => ((if α = 0 then ![1 / 2, -3 / 2, 0, -1] α else 0) / κ) * Real.exp (-1 * w 0) := by
    intro α; funext w
    simp only [TW]
    split_ifs <;> ring_nf
  simp only [divT, e, pd_cexp0, Fin.sum_univ_four]
  simp
  ring

theorem eqRow809Printed : EqRow809Printed := by
  intro κ hκ
  have h53 : ∀ z μ ν, row47 gW z μ ν = rhs53 gW κ (TW κ) μ ν z := fun z μ ν => by
    rw [row47_gW, rhs53_gW κ hκ]
  refine ⟨gW_smooth, gW_symm, sqrtg_gW, h53, fun z => ?_⟩
  have hdet : ∀ y ∈ (Set.univ : Set Pt), (gW y).det ≠ 0 := fun y _ => by rw [gW_det]; norm_num
  have hrow := ((eqRow809 Set.univ gW isOpen_univ (fun μ ν => (gW_C2 μ ν).contDiffOn) (fun y _ => gW_symm y) hdet
    κ hκ (TW κ) z (Set.mem_univ z) (h53 z)).2 (fun y _ => sqrtg_gW y) 0).1
  refine ⟨dgT_gW κ z, by rw [hrow, dgT_gW]; ring, divT_TW κ z, ?_⟩
  rw [divT_TW, dgT_gW]
  field_simp
  ring

/-! ## Further lemmas -/

/-- κ ≠ 0 is needed in `Eq57`: with κ = 0 the field (4) satisfies the first row of (53) everywhere for every T
(its left side is 0, leg 31's `row47_flat`, and its right side has the factor κ), √−g = 1, and with leg 33's `TQ`
(T^σ_μ = ¼ δ^σ_μ x₁) the left side of (57) at σ = 1 is ¼ at every point. -/
theorem eq57_needs_kappa :
    (∀ z μ ν, row47 flatMetric z μ ν = rhs53 flatMetric 0 TQ μ ν z) ∧ (∀ z, sqrtg flatMetric z = 1)
      ∧ ∀ z, divT TQ 0 z + 1 / 2 * dgT flatMetric TQ 0 z = 1 / 4 := by
  refine ⟨fun z μ ν => ?_, sqrtg_flat, fun z => ?_⟩
  · rw [row47_flat]; simp [rhs53]
  · have hg : ∀ μ ν, gdu flatMetric 0 z μ ν = 0 := fun μ ν => by
      simp [gdu, flatMetric, pd_const']
    have e : ∀ α, (TQ α 0) = fun w : Pt => (if α = 0 then 1 / 4 else 0) * w 0 := fun α => funext fun w => by
      simp only [TQ]; split_ifs <;> ring
    simp only [divT, dgT, hg, e, pd_cmul, pd_coord', zero_mul, Finset.sum_const_zero, mul_zero, add_zero,
      Fin.sum_univ_four]
    norm_num

/-- A function on the coordinate space whose four partial derivatives vanish at x has zero derivative at x. -/
theorem fderiv_zero_of_pd {f : Pt → ℝ} {x : Pt} (h : ∀ c, pd f c x = 0) : fderiv ℝ f x = 0 := by
  ext v
  have hv : v = ∑ c, v c • (Pi.single c (1 : ℝ) : Pt) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, _root_.zero_apply]
  exact Finset.sum_eq_zero fun c _ => by rw [show fderiv ℝ f x (Pi.single c 1) = pd f c x from rfl, h c, mul_zero]

/-- "wenn die g^{μν} konstant sind" on a region: where g is C¹, symmetric and of nonzero determinant on an open,
preconnected U, the second term without its factor ½, ∂g^{μν}/∂x_σ T_{μν}, vanishes at every point of U for every σ and
every T with T_{μν} symmetric there if and only if every g^{μν} is constant on U, and then every g_{μν} is constant on U
as well. -/
theorem onlyConst_region {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U) (hpc : IsPreconnected U)
    (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hdet : ∀ y ∈ U, (g y).det ≠ 0) :
    ((∀ y ∈ U, ∀ σ (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ μ ν, Tlow g T μ ν y = Tlow g T ν μ y) → dgT g T σ y = 0)
      ↔ ∀ y ∈ U, ∀ y' ∈ U, ∀ μ ν, gup (g y) μ ν = gup (g y') μ ν)
    ∧ ((∀ y ∈ U, ∀ y' ∈ U, ∀ μ ν, gup (g y) μ ν = gup (g y') μ ν) → ∀ y ∈ U, ∀ y' ∈ U, ∀ μ ν, g y μ ν = g y' μ ν) := by
  have hgd : ∀ y ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y := fun y hy μ ν =>
    ((hC1 μ ν).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hupd : ∀ y ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun z => gup (g z) μ ν) y := fun y hy μ ν => by
    simp only [gup_apply]
    exact (Einstein1915.Nov4.contDiffAt_inv (fun i j => (hC1 i j).contDiffAt (hU.mem_nhds hy)) (hdet y hy) ν μ)
      |>.differentiableAt one_ne_zero
  -- constancy on U of a function differentiable on U with all partials 0 there
  have const_of : ∀ f : Pt → ℝ, (∀ y ∈ U, DifferentiableAt ℝ f y) → (∀ y ∈ U, ∀ c, pd f c y = 0) →
      ∀ y ∈ U, ∀ y' ∈ U, f y = f y' := fun f hf h0 y hy y' hy' =>
    hU.is_const_of_fderiv_eq_zero hpc (fun z hz => (hf z hz).differentiableWithinAt)
      (fun z hz => fderiv_zero_of_pd (h0 z hz)) hy hy'
  -- partials of a function constant on the open U vanish there
  have pd_of_const : ∀ f : Pt → ℝ, (∀ y ∈ U, ∀ y' ∈ U, f y = f y') → ∀ y ∈ U, ∀ c, pd f c y = 0 :=
    fun f hf y hy c => by
      have e : f =ᶠ[nhds y] fun _ => f y := Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hf z hz y hy
      rw [Einstein1915.Nov4.pd_eq_of_eventuallyEq e, pd_const']
  refine ⟨⟨fun h y hy y' hy' μ ν => ?_, fun h y hy σ T hT => ?_⟩, fun h y hy y' hy' μ ν => ?_⟩
  · have h0 : ∀ z ∈ U, ∀ c, pd (fun w => gup (g w) μ ν) c z = 0 := fun z hz c =>
      ((onlyConst_i hU hz hs (hdet z hz)).1 (h z hz)) c μ ν
    exact const_of _ (fun z hz => hupd z hz μ ν) h0 y hy y' hy'
  · have h0 : ∀ σ μ ν, gdu g σ y μ ν = 0 := fun σ μ ν => pd_of_const _ (fun z hz z' hz' => h z hz z' hz' μ ν) y hy σ
    exact (onlyConst_i hU hy hs (hdet y hy)).2 h0 σ T hT
  · have h0 : ∀ z ∈ U, ∀ c, pd (fun w => g w μ ν) c z = 0 := fun z hz c => by
      have hu : ∀ σ a b, gdu g σ z a b = 0 := fun σ a b =>
        pd_of_const _ (fun w hw w' hw' => h w hw w' hw' a b) z hz σ
      have e := dg_symm hU hz hs (hgd z hz) (hdet z hz) (Pi.single c 1) μ ν
      have h00 : ∀ α β, fderiv ℝ (fun w => gup (g w) α β) z (Pi.single c 1) = 0 := fun α β => hu c α β
      simp only [h00, mul_zero, Finset.sum_const_zero, neg_zero] at e
      exact e
    exact const_of _ (fun z hz => hgd z hz μ ν) h0 y hy y' hy'

/-- The antisymmetric J with J₁₂ = 1, J₂₁ = −1 (Einstein's indices; Lean's J 0 1, J 1 0). -/
noncomputable def Jm : Matrix (Fin 4) (Fin 4) ℝ :=
  fun c d => if c = 0 ∧ d = 1 then 1 else if c = 1 ∧ d = 0 then -1 else 0

/-- The field (4) plus x₁ J: g₁₂ = x₁, g₂₁ = −x₁, symmetric only where x₁ = 0. -/
noncomputable def gJ : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => flatMetric z + z 0 • Jm

theorem gJ_ce (c d : Fin 4) : (fun z => gJ z c d) = fun z : Pt => flatMetric 0 c d + Jm c d * z 0 := by
  funext z; simp [gJ, flatMetric, mul_comm]

theorem gJ_zero : gJ 0 = flatMetric 0 := by
  ext i j; simp [gJ]

theorem gJ_smooth (c d : Fin 4) : ContDiff ℝ ∞ (fun z => gJ z c d) := by
  rw [gJ_ce]
  exact contDiff_const.add (contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff)

theorem pd_gJ (c d σ : Fin 4) (x : Pt) : pd (fun z => gJ z c d) σ x = if σ = 0 then Jm c d else 0 := by
  have h : HasDerivAt (fun s => flatMetric 0 c d + Jm c d * s) (Jm c d) (x 0) := by
    simpa using ((hasDerivAt_id (x 0)).const_mul (Jm c d)).const_add (flatMetric 0 c d)
  rw [gJ_ce, pd_comp0 h]

theorem gJ_det0 : (gJ 0).det = -1 := by
  rw [gJ_zero]; simp [flatMetric, det_diagonal, Fin.prod_univ_four]

/-- At the origin ∂g^{μν}/∂x_σ of `gJ` is J for σ = 1 (Lean's 0) and 0 otherwise (leg 27's `dgup`, which needs no
symmetry of g). -/
theorem gdu_gJ0 (σ μ ν : Fin 4) : gdu gJ σ 0 μ ν = if σ = 0 then Jm μ ν else 0 := by
  have hg : ∀ μ ν, DifferentiableAt ℝ (fun z => gJ z μ ν) (0 : Pt) := fun μ ν =>
    (gJ_smooth μ ν).differentiable (by simp) 0
  have hd : (gJ 0).det ≠ 0 := by rw [gJ_det0]; norm_num
  have e := dgup hg hd (Pi.single σ 1) μ ν
  have hup : ∀ a b, gup (gJ 0) a b = flatMetric 0 b a := fun a b => by rw [gup_apply, gJ_zero, flat_inv0]
  show fderiv ℝ (fun z => gup (gJ z) μ ν) 0 (Pi.single σ 1) = _
  rw [e]
  simp only [hup, show ∀ c d, fderiv ℝ (fun z => gJ z c d) 0 (Pi.single σ 1) = pd (fun z => gJ z c d) σ 0 from
    fun _ _ => rfl, pd_gJ]
  by_cases hσ : σ = 0
  · subst hσ
    fin_cases μ <;> fin_cases ν <;> simp [Jm, flatMetric, Fin.sum_univ_four, Matrix.diagonal_apply]
  · simp [hσ]

/-- The symmetry of g near the point is needed for the first equivalence of `EqOnlyConst810`: `gJ` is C^∞, symmetric at
the origin, with det g = −1 there, and at the origin the second term without its factor ½, ∂g^{μν}/∂x_σ T_{μν}, vanishes
for every σ and every T with T_{μν} symmetric there, while ∂g^{12}/∂x₁ = 1. -/
theorem eqOnlyConst_needs_local_symm :
    (∀ μ ν, ContDiff ℝ ∞ (fun z => gJ z μ ν)) ∧ (∀ μ ν, gJ 0 μ ν = gJ 0 ν μ) ∧ (gJ 0).det = -1
      ∧ (∀ σ (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ μ ν, Tlow gJ T μ ν 0 = Tlow gJ T ν μ 0) → dgT gJ T σ 0 = 0)
      ∧ gdu gJ 0 0 0 1 = 1 := by
  refine ⟨gJ_smooth, fun μ ν => ?_, gJ_det0, fun σ T hT => ?_, by simp [gdu_gJ0, Jm]⟩
  · rw [gJ_zero]
    by_cases h : μ = ν
    · subst h; rfl
    · simp [flatMetric, h, Ne.symm h]
  · simp only [dgT, gdu_gJ0]
    by_cases hσ : σ = 0
    · simp [hσ, Jm, Fin.sum_univ_four]
      linarith [hT 0 1]
    · simp [hσ]

end Einstein1916.Grundlage
