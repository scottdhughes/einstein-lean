import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs34
import EinsteinFormal.Grundlage1916.Statements35

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 19, leg 35

The seven Props of `Statements35.lean`.

* (58), (58a), (58b) at a point: T^{αβ} of (58) is symmetric where g is (leg 27's `gup_symm`; `T58_symm`, `eq58`);
  the lowering g_{μα} g_{νβ} T^{αβ} is −g_{μν} p + u_μ u_ν ϱ where det g ≠ 0, the sum over β being (g g⁻¹)_{να}
  (leg 27's `g_gup`), with no symmetry (`low58_eq`), and symmetric where g is (`low58_symm`); in the field (4) with
  `uBoost`, u_μ = (−¾, 0, 0, 5/4) (`flat_ulow`, `eq58a`). T_{μν} of (58b) is the lowering where g is symmetric at the
  point, with no condition on det g (`Tlow_Tfl`); T^{αβ} of (58b) is (58) where det g ≠ 0, through
  g^{σβ} g_{σγ} = δ (leg 27's `gup_g`; `Tup_Tfl`); its Laue scalar is ϱ g_{αβ} u^α u^β − 4p (`laue_Tfl`, `eq58b`).
* The footnote: with g = (4), u¹ = u² = u³ = 0 and the normalization at x, (u⁴)² = 1 and T_4^4 = ϱ − p
  (`eqFootnote811`).
* (58b) put into (57a): ∂T_σ^α/∂x_α by the product rule (`ulow_diff`, `pd_ulow`, `pd_Tfl`); the right side of (57a)
  for (58b) is Γ^α_{σα} p − ϱ Γ^α_{σβ} u_α u^β (`rhs57a_Tfl`), so the difference is `fluidR` − Γ^α_{σα} p
  (`euler_i`); Γ^α_{σα} = 0 where g is C¹ and symmetric with √−g = 1 on U (leg 26's `chr23_symm`, leg 34's
  `chr_trace`; `gam_trace`, `diff_of_C1`, `euler_ii`). With leg 33's `gE`, p = −1 and ϱ = 0, (58b) is leg 34's `Tid`
  (`Tfl_gE`), and leg 34's `divT_const`, `half_dgT`, `dgT_gE_Tid` give −½ at σ = 4 (`eqEuler811`).
* The split: the product rule on ∂(ϱ u^α u_σ)/∂x_α (`split_i`); the normalization as Σ_σ u^σ u_σ (`norm58_sum`);
  Γ^α_{σβ} g_{αγ} u^γ = −[σβ, γ] u^γ where g is symmetric at the point with det g ≠ 0 (leg 34's `br_lower`;
  `gam_lower`); the derivative of the normalization by the product rule (`pd_norm58`), 0 where the normalization
  holds on an open set, so that u^σ `fluidE` σ is a linear combination of these four derivatives and of the
  normalization at x (`proj_fluidE`); the equivalence with det g ≠ 0 from √−g = 1 (leg 32's `det_of_sqrtg`;
  `split_iii`). `uLin` in the field (4) through ∂/∂x₄ of a function of x₄ alone (`pd_comp3`, `pd_cexp3`, `ulow_uLin`;
  leg 29's `gam_flat`; `eqEulerSplit`).
* (57a) contained in (53): leg 34's `eq57` gives (57) for (58b) on U, and the second clause of its `eq57a` turns it
  into (57a), the symmetry of T^{αβ} of (58b) coming from `Tup_Tfl` and `T58_symm` with det g ≠ 0 from √−g = 1
  (`contained_i`); the right side of the first row of (53) for (58b) is symmetric where g is symmetric at the point
  (`rhs53_Tfl_symm`), its left side where g is symmetric near it (leg 32's `row47_symm`; `contained_ii`).
* The field `gF`: its components as c e^{k x₄} (`cF`, `kF`, `gF_ce`, `pd_gF`), its inverse, determinant −1, √−g = 1,
  symmetry and smoothness (`gF_inv`, `gup_gF`, `gF_det`, `sqrtg_gF`, `gF_symm`, `gF_smooth`, `gF_C`); its ten nonzero
  Γ^τ_{μν} as c e^{k x₄} (`cGF`, `kGF`, `gam_gF`; e^{6t} and e^{8t} as powers of e^t, `exp6`, `exp8`, with leg 34's
  `exp2`) and their derivatives (`pd_gamF`); the left side of the first row of (53),
  diag(−6e^{8x₄}, −6e^{8x₄}, −6e^{8x₄}, 12) (`row47_gF`); u_σ (`ulow_gF`), T^α_σ of (58b),
  diag(9, 9, 9, 3) e^{6x₄}/κ (`Tfl_gF`), and the right side of (53), the same diagonal (`rhs53_gF`); the normalization
  (`norm58_gF`) and `uF` differentiable (`uF_diff`); `fluidC` = `fluidE` = 0 at every point through `contained_i` and
  `split_iii` (`eqContained812`).
* Further lemmas, each a clause with one hypothesis deleted and refuted (not shown necessary): the symmetry of g in
  `Eq58`, in the second clause of `Eq58a` and in the second of `Eq58b`, through leg 32's `Gup1` and its entries
  (`Gup1_01`, `Gup1_10`, `Gup1Inv_01`, `Gup1Inv_10`; `eq58_needs_symm`, `eq58a_needs_symm`, `eq58b_needs_symm`); det g ≠
  0 in the first clause of `Eq58a` and the first two of `Eq58b`, through diag(−1, −1, 0, 1), where Lean's g^{μν} is 0
  (`gDeg`, `uE4`, `gup_gDeg`, `gDeg_symm`, `eq58a_needs_det`, `eq58b_needs_det`); the differentiability of p in the
  first clause of `EqEuler811` under the total `pd`, through p = |x₁| (`abs0_not_diff`, `Tfl_abs3`, `Tfl_abs`,
  `euler_needs_diff_p`); det g ≠ 0 in the second clause of `EqEulerSplit`, through diag(0, −1, −1, e^{2x₄}) (`gSing`,
  `uSing`, `gup_gSing`, `ulow_gSing`, `split_needs_det`); κ ≠ 0 in the first clause of `EqContained812`, the field (4)
  with κ = 0 and ϱ = x₄ (`contained_needs_kappa`). That clause holds for every T^α_σ, through leg 32's `eqTSymForced`
  (`contained_general`); its second clause uses the form (58b), an arbitrary array failing it (`ten_needs_fluid`).
-/

open Einstein1915.Nov4 (Pt pd br pd_eq_of_eventuallyEq pd_add pd_sub pd_neg pd_sum pd_const pd_const_mul pd_mul)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

/-! ## (58), (58a), (58b): algebra at a point -/

theorem T58_symm {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hsy : ∀ μ ν, g x μ ν = g x ν μ)
    (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (α β : Fin 4) : T58 g p ρ u α β x = T58 g p ρ u β α x := by
  simp only [T58, gup_symm (g x) hsy α β]
  ring

theorem eq58 : Eq58 := fun _ p ρ u _ hsy => T58_symm hsy p ρ u

/-- g_{μα} g_{νβ} T^{αβ} = −g_{μν} p + u_μ u_ν ϱ where det g ≠ 0 (no symmetry: the sum over β is (g g⁻¹)_{να}). -/
theorem low58_eq {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hd : (g x).det ≠ 0) (p ρ : Pt → ℝ)
    (u : Fin 4 → Pt → ℝ) (μ ν : Fin 4) :
    low58 g p ρ u μ ν x = -g x μ ν * p x + ulow g u μ x * ulow g u ν x * ρ x := by
  have e0 : low58 g p ρ u μ ν x = -p x * ∑ α, g x μ α * ∑ β, g x ν β * gup (g x) α β
      + ρ x * ∑ α, ∑ β, g x μ α * u α x * (g x ν β * u β x) := by
    simp only [low58, T58, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  have e1 : ∑ α, g x μ α * ∑ β, g x ν β * gup (g x) α β = g x μ ν := by
    simp only [g_gup (g x) hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have e2 : ∑ α, ∑ β, g x μ α * u α x * (g x ν β * u β x) = ulow g u μ x * ulow g u ν x := by
    simp only [ulow, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e0, e1, e2]
  ring

theorem low58_symm {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hsy : ∀ μ ν, g x μ ν = g x ν μ) (p ρ : Pt → ℝ)
    (u : Fin 4 → Pt → ℝ) (μ ν : Fin 4) : low58 g p ρ u μ ν x = low58 g p ρ u ν μ x := by
  simp only [low58]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [T58_symm hsy p ρ u β α]
  ring

theorem flat_ulow (z : Pt) (σ : Fin 4) : ulow flatMetric uBoost σ z = ![-3 / 4, 0, 0, 5 / 4] σ := by
  fin_cases σ <;> norm_num [ulow, flatMetric, uBoost, diagonal_apply]

theorem eq58a : Eq58a := by
  refine ⟨fun g p ρ u x hd => low58_eq hd p ρ u, fun g p ρ u x hsy => low58_symm hsy p ρ u, fun z => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [norm58, flatMetric, uBoost, Fin.sum_univ_four, diagonal_apply]
    norm_num
  · simp only [T58aFix, flat_ulow]
    simp [flatMetric]
    norm_num
  · simp only [T58aFix, flat_ulow]
    simp [flatMetric]
  · rw [low58_eq (flat_det z), flat_ulow, flat_ulow]
    simp [flatMetric]

/-- T_{μν} of (58b) where g is symmetric at the point (no condition on det g). -/
theorem Tlow_Tfl {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hsy : ∀ μ ν, g x μ ν = g x ν μ) (p ρ : Pt → ℝ)
    (u : Fin 4 → Pt → ℝ) (μ ν : Fin 4) :
    Tlow g (Tfl g p ρ u) μ ν x = -g x μ ν * p x + ulow g u μ x * ulow g u ν x * ρ x := by
  have e : ∑ α, g x α ν * u α x = ulow g u ν x := by
    simp only [ulow]
    exact Finset.sum_congr rfl fun α _ => by rw [hsy α ν]
  have e0 : Tlow g (Tfl g p ρ u) μ ν x
      = -∑ α, g x α ν * (if α = μ then 1 else 0) * p x + ulow g u μ x * ρ x * ∑ α, g x α ν * u α x := by
    simp only [Tlow, Tfl, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  rw [e0, e]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem Tup_Tfl {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hd : (g x).det ≠ 0) (p ρ : Pt → ℝ)
    (u : Fin 4 → Pt → ℝ) (α β : Fin 4) : Tup g (Tfl g p ρ u) α β x = T58 g p ρ u α β x := by
  have e : ∑ σ, gup (g x) σ β * ulow g u σ x = u β x := by
    have e1 : ∑ σ, gup (g x) σ β * ulow g u σ x = ∑ γ, (∑ σ, gup (g x) σ β * g x σ γ) * u γ x := by
      simp only [ulow, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [e1]
    simp only [gup_g (g x) hd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have e0 : Tup g (Tfl g p ρ u) α β x
      = -∑ σ, gup (g x) σ β * (if α = σ then 1 else 0) * p x + u α x * ρ x * ∑ σ, gup (g x) σ β * ulow g u σ x := by
    simp only [Tup, Tfl, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [e0, e]
  simp only [T58, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem laue_Tfl (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt) :
    laue (Tfl g p ρ u) x = ρ x * norm58 g u x - 4 * p x := by
  simp only [laue, Tfl, norm58, ulow, Fin.sum_univ_four]
  simp
  ring

theorem eq58b : Eq58b := by
  refine ⟨fun g p ρ u x hd => Tup_Tfl hd p ρ u, fun g p ρ u x hd hsy μ ν => ?_, fun g p ρ u x => ?_⟩
  · rw [Tlow_Tfl hsy, low58_eq hd]
  · refine ⟨laue_Tfl g p ρ u x, fun h => ?_⟩
    rw [laue_Tfl, h, mul_one]

/-! ## Footnote 1) of p. 811 -/

theorem eqFootnote811 : EqFootnote811 := by
  intro g p ρ u x hg h0 h1 h2 hn
  have hn' : u 3 x * u 3 x = 1 := by
    simp only [norm58, hg, Fin.sum_univ_four, diagonal_apply, h0, h1, h2] at hn
    simpa using hn
  have e : Tfl g p ρ u 3 3 x = ρ x - p x := by
    simp only [Tfl, ulow, hg, Fin.sum_univ_four, diagonal_apply, h0, h1, h2]
    simp
    rw [show u 3 x * u 3 x * ρ x = (u 3 x * u 3 x) * ρ x by ring, hn']
    ring
  refine ⟨e, by rw [e]; ring, ?_⟩
  rw [e]
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

/-! ## (58b) put into (57a) -/

section Diff

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {p ρ : Pt → ℝ} {u : Fin 4 → Pt → ℝ} {x : Pt}

theorem ulow_diff (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hu : ∀ α, DifferentiableAt ℝ (u α) x)
    (σ : Fin 4) : DifferentiableAt ℝ (ulow g u σ) x := by
  unfold ulow
  exact DifferentiableAt.fun_sum fun β _ => (hg σ β).mul (hu β)

/-- ∂(g_{σβ} dx_β/ds)/∂x_α by the product rule. -/
theorem pd_ulow (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hu : ∀ α, DifferentiableAt ℝ (u α) x)
    (σ α : Fin 4) :
    pd (ulow g u σ) α x = ∑ β, (g x σ β * pd (u β) α x + u β x * pd (fun z => g z σ β) α x) := by
  unfold ulow
  rw [pd_sum (F := fun β z => g z σ β * u β z) (fun β => (hg σ β).mul (hu β))]
  exact Finset.sum_congr rfl fun β _ => pd_mul (hg σ β) (hu β) α

/-- ∂T_σ^α/∂x_α of (58b), one term. -/
theorem pd_Tfl (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hp : DifferentiableAt ℝ p x)
    (hρ : DifferentiableAt ℝ ρ x) (hu : ∀ α, DifferentiableAt ℝ (u α) x) (α σ : Fin 4) :
    pd (Tfl g p ρ u α σ) α x
      = -(if α = σ then 1 else 0) * pd p α x + pd (fun z => ρ z * u α z * ulow g u σ z) α x := by
  have e : Tfl g p ρ u α σ = fun z => -(if α = σ then (1 : ℝ) else 0) * p z + ρ z * u α z * ulow g u σ z := by
    funext z; simp only [Tfl]; ring
  have hh : DifferentiableAt ℝ (fun z => ρ z * u α z * ulow g u σ z) x := (hρ.mul (hu α)).mul (ulow_diff hg hu σ)
  rw [e, pd_add (f := fun z => -(if α = σ then (1 : ℝ) else 0) * p z) (h := fun z => ρ z * u α z * ulow g u σ z)
    (hp.const_mul _) hh, pd_const_mul hp]

/-- The right side of (57a) for (58b). -/
theorem rhs57a_Tfl (σ : Fin 4) :
    rhs57a g (Tfl g p ρ u) σ x
      = (∑ α, Gam45 g σ α α x) * p x - ρ x * ∑ α, ∑ β, Gam45 g σ β α x * ulow g u α x * u β x := by
  have e : ∀ α, ∑ β, Gam45 g σ β α x * Tfl g p ρ u β α x
      = -(Gam45 g σ α α x * p x) + ρ x * ∑ β, Gam45 g σ β α x * ulow g u α x * u β x := fun α => by
    simp only [Tfl, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    arith_congr
    · rw [Finset.sum_eq_single α (fun b _ hb => by simp [hb]) (by simp)]
      simp
    · exact Finset.sum_congr rfl fun β _ => by ring
  simp only [rhs57a, e, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  ring

theorem euler_i (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hp : DifferentiableAt ℝ p x)
    (hρ : DifferentiableAt ℝ ρ x) (hu : ∀ α, DifferentiableAt ℝ (u α) x) (σ : Fin 4) :
    divT (Tfl g p ρ u) σ x - rhs57a g (Tfl g p ρ u) σ x
      = fluidR g p ρ u σ x - (∑ α, Gam45 g σ α α x) * p x := by
  simp only [divT, pd_Tfl hg hp hρ hu, rhs57a_Tfl, fluidR, Finset.sum_add_distrib]
  simp only [neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

end Diff

/-- Γ^α_{σα} = 0 where g is C¹ and symmetric with √−g = 1 on U (leg 34's `chr_trace` through leg 26's
`chr23_symm`). -/
theorem gam_trace {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U)
    (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (h1 : ∀ z ∈ U, sqrtg g z = 1) {x : Pt} (hx : x ∈ U) (σ : Fin 4) : ∑ α, Gam45 g σ α α x = 0 := by
  have e : ∑ α, Gam45 g σ α α x = -∑ α, chr23 g α σ α x := by
    simp only [Gam45, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun α _ => chr23_symm hU hx hs σ α α)
  rw [e, chr_trace hU hC1 hs h1 hx σ, neg_zero]

theorem diff_of_C1 {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U) {n : WithTop ℕ∞}
    (hn : n ≠ 0) (hC : ∀ μ ν, ContDiffOn ℝ n (fun y => g y μ ν) U) {x : Pt} (hx : x ∈ U) :
    ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x := fun μ ν =>
  ((hC μ ν).contDiffAt (hU.mem_nhds hx)).differentiableAt hn

theorem euler_ii {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {p ρ : Pt → ℝ} {u : Fin 4 → Pt → ℝ}
    (hU : IsOpen U) (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (h1 : ∀ z ∈ U, sqrtg g z = 1) {x : Pt} (hx : x ∈ U) (hp : DifferentiableAt ℝ p x) (hρ : DifferentiableAt ℝ ρ x)
    (hu : ∀ α, DifferentiableAt ℝ (u α) x) (σ : Fin 4) :
    divT (Tfl g p ρ u) σ x = rhs57a g (Tfl g p ρ u) σ x ↔ fluidR g p ρ u σ x = 0 := by
  have h := euler_i (diff_of_C1 hU one_ne_zero hC1 hx) hp hρ hu σ
  rw [gam_trace hU hC1 hs h1 hx σ, zero_mul, sub_zero] at h
  constructor
  · intro h57; rw [← h, h57, sub_self]
  · intro hR; rw [hR] at h; linarith

theorem Tfl_gE (u : Fin 4 → Pt → ℝ) (α σ : Fin 4) (z : Pt) :
    Tfl gE (fun _ => -1) (fun _ => 0) u α σ z = Tid α σ z := by
  simp only [Tfl, Tid]
  split_ifs <;> ring

theorem eqEuler811 : EqEuler811 := by
  refine ⟨fun g p ρ u x hg hp hρ hu σ => euler_i hg hp hρ hu σ,
    fun U g p ρ u hU hC1 hs h1 x hx hp hρ hu σ => euler_ii hU hC1 hs h1 hx hp hρ hu σ, fun u => ?_⟩
  have eT : Tfl gE (fun _ => -1) (fun _ => 0) u = Tid := funext fun α => funext fun σ => funext fun z => Tfl_gE u α σ z
  refine ⟨Tfl_gE u, fun σ z => ?_, fun z => ?_⟩
  · simp [fluidR, pd_const]
  · rw [eT, divT_const Tid (fun α σ z w => by simp [Tid]) 3 z]
    have hd : (gE z).det ≠ 0 := by rw [gE_det]; exact neg_ne_zero.mpr (Real.exp_pos _).ne'
    have hT : ∀ α β, Tup gE Tid α β z = Tup gE Tid β α z := fun α β => by
      rw [Tup_gE_Tid, Tup_gE_Tid, gup_symm (gE z) (gE_symm z)]
    have h := half_dgT isOpen_univ (Set.mem_univ z) (fun y _ => gE_symm y)
      (fun a b => (gE_smooth a b).differentiable (by simp) z) hd Tid hT 3
    rw [dgT_gE_Tid] at h
    linarith

/-! ## The equations written out: energy and motion -/

section Split

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {p ρ : Pt → ℝ} {u : Fin 4 → Pt → ℝ} {x : Pt}

theorem split_i (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hρ : DifferentiableAt ℝ ρ x)
    (hu : ∀ α, DifferentiableAt ℝ (u α) x) (σ : Fin 4) :
    fluidR g p ρ u σ x = ulow g u σ x * fluidC p ρ u x + fluidE g p ρ u σ x := by
  have hm : ∀ α, pd (fun z => ρ z * u α z * ulow g u σ z) α x
      = ρ x * u α x * pd (ulow g u σ) α x + ulow g u σ x * pd (fun z => ρ z * u α z) α x := fun α =>
    pd_mul (f := fun z => ρ z * u α z) (h := ulow g u σ) (hρ.mul (hu α)) (ulow_diff hg hu σ) α
  simp only [fluidR, fluidC, fluidE, hm, Fin.sum_univ_four]
  ring

theorem norm58_sum (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → Pt → ℝ) (y : Pt) :
    ∑ σ, u σ y * ulow g u σ y = norm58 g u y := by
  simp only [norm58, ulow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

/-- Γ^α_{σβ} g_{αγ} dx_γ/ds = −[σβ, γ] dx_γ/ds where g is symmetric at the point with det g ≠ 0 (leg 34's
`br_lower`). -/
theorem gam_lower (hsy : ∀ μ ν, g x μ ν = g x ν μ) (hd : (g x).det ≠ 0) (σ β : Fin 4) :
    ∑ α, Gam45 g σ β α x * ulow g u α x = -∑ γ, br g σ β γ x * u γ x := by
  have e : ∀ γ, br g σ β γ x = ∑ α, g x α γ * chr23 g σ β α x := fun γ => by
    rw [br_lower hsy hd σ β γ]
    exact Finset.sum_congr rfl fun α _ => by rw [hsy γ α]
  simp only [Gam45, ulow, e, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => by ring

/-- ∂(g_{ab} dx_a/ds dx_b/ds)/∂x_α by the product rule. -/
theorem pd_norm58 (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hu : ∀ α, DifferentiableAt ℝ (u α) x)
    (α : Fin 4) :
    pd (norm58 g u) α x = ∑ a, ∑ b, (g x a b * u a x * pd (u b) α x
      + u b x * (g x a b * pd (u a) α x + u a x * pd (fun z => g z a b) α x)) := by
  unfold norm58
  rw [pd_sum (F := fun a z => ∑ b, g z a b * u a z * u b z)
    (fun a => DifferentiableAt.fun_sum fun b _ => ((hg a b).mul (hu a)).mul (hu b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_sum (F := fun b z => g z a b * u a z * u b z) (fun b => ((hg a b).mul (hu a)).mul (hu b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pd_mul (f := fun z => g z a b * u a z) (h := u b) ((hg a b).mul (hu a)) (hu b), pd_mul (hg a b) (hu a)]

/-- Unprinted: dx_σ/ds `fluidE` = 0, summed over σ, where g is symmetric at x with det g ≠ 0 there and the
normalization holds on an open set around x. -/
theorem proj_fluidE {U : Set Pt} (hU : IsOpen U) (hx : x ∈ U) (hsy : ∀ μ ν, g x μ ν = g x ν μ)
    (hd : (g x).det ≠ 0) (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x)
    (hu : ∀ α, DifferentiableAt ℝ (u α) x) (hN : ∀ y ∈ U, norm58 g u y = 1) :
    ∑ σ, u σ x * fluidE g p ρ u σ x = 0 := by
  have hN0 : ∀ α, pd (norm58 g u) α x = 0 := fun α => by
    rw [pd_eq_of_eventuallyEq (h := fun _ => (1 : ℝ)) (Filter.eventually_of_mem (hU.mem_nhds hx) hN) α, pd_const]
  have hd0 : ∀ α, ∑ a, ∑ b, (g x a b * u a x * pd (u b) α x
      + u b x * (g x a b * pd (u a) α x + u a x * pd (fun z => g z a b) α x)) = 0 := fun α => by
    rw [← pd_norm58 hg hu α, hN0 α]
  have hnx := hN x hx
  have hGs : ∀ σ, ∑ α, ∑ β, Gam45 g σ β α x * ulow g u α x * u β x
      = ∑ β, (-∑ γ, br g σ β γ x * u γ x) * u β x := fun σ => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => by rw [← gam_lower (u := u) hsy hd σ β, Finset.sum_mul]
  simp only [fluidE, pd_ulow hg hu, hGs]
  simp only [norm58, ulow, br, Fin.sum_univ_four] at hd0 hnx ⊢
  have h0 := hd0 0
  have h1 := hd0 1
  have h2 := hd0 2
  have h3 := hd0 3
  rw [hsy 1 0, hsy 2 0, hsy 3 0, hsy 2 1, hsy 3 1, hsy 3 2] at h0 h1 h2 h3 hnx ⊢
  linear_combination (ρ x / 2) * (u 0 x * h0 + u 1 x * h1 + u 2 x * h2 + u 3 x * h3)
    + (u 0 x * pd p 0 x + u 1 x * pd p 1 x + u 2 x * pd p 2 x + u 3 x * pd p 3 x) * hnx

end Split

theorem split_iii {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {p ρ : Pt → ℝ} {u : Fin 4 → Pt → ℝ}
    (hU : IsOpen U) (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (h1 : ∀ z ∈ U, sqrtg g z = 1) (hN : ∀ y ∈ U, norm58 g u y = 1) {x : Pt} (hx : x ∈ U)
    (hp : DifferentiableAt ℝ p x) (hρ : DifferentiableAt ℝ ρ x) (hu : ∀ α, DifferentiableAt ℝ (u α) x) :
    (∀ σ, divT (Tfl g p ρ u) σ x = rhs57a g (Tfl g p ρ u) σ x) ↔
      fluidC p ρ u x = 0 ∧ ∀ σ, fluidE g p ρ u σ x = 0 := by
  have hgx := diff_of_C1 hU one_ne_zero hC1 hx
  have hE := proj_fluidE (p := p) (ρ := ρ) hU hx (hs x hx) (det_of_sqrtg (h1 x hx)) hgx hu hN
  have hR := split_i (p := p) hgx hρ hu
  have hnx : ∑ σ, u σ x * ulow g u σ x = 1 := by rw [norm58_sum]; exact hN x hx
  have hC : ∑ σ, u σ x * fluidR g p ρ u σ x = fluidC p ρ u x := by
    calc ∑ σ, u σ x * fluidR g p ρ u σ x
        = (∑ σ, u σ x * ulow g u σ x) * fluidC p ρ u x + ∑ σ, u σ x * fluidE g p ρ u σ x := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ _ => by rw [hR σ]; ring
      _ = fluidC p ρ u x := by rw [hnx, hE]; ring
  constructor
  · intro h
    have hR0 : ∀ σ, fluidR g p ρ u σ x = 0 := fun σ => (euler_ii hU hC1 hs h1 hx hp hρ hu σ).1 (h σ)
    have hC0 : fluidC p ρ u x = 0 := by rw [← hC]; simp [hR0]
    refine ⟨hC0, fun σ => ?_⟩
    have := hR σ
    rw [hR0 σ, hC0, mul_zero, zero_add] at this
    exact this.symm
  · rintro ⟨hC0, hE0⟩ σ
    exact (euler_ii hU hC1 hs h1 hx hp hρ hu σ).2 (by rw [hR σ, hC0, hE0 σ]; ring)

/-- A function of x₄ (Lean's x₃) alone: its ∂/∂x_a is F′ for a = 3 and 0 otherwise (leg 33's `pd_comp0` at x₄). -/
theorem pd_comp3 {F : ℝ → ℝ} {F' : ℝ} {x : Pt} (hF : HasDerivAt F F' (x 3)) (a : Fin 4) :
    pd (fun z : Pt => F (z 3)) a x = if a = 3 then F' else 0 := by
  have h : HasFDerivAt (fun z : Pt => F (z 3))
      (F' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x :=
    hF.comp_hasFDerivAt x (hasFDerivAt_apply 3 x)
  simp only [pd]
  rw [h.fderiv]
  by_cases ha : a = 3
  · subst ha; simp
  · simp [ha, Ne.symm ha]

/-- c · e^{k x₄} (Lean's x₃): its ∂/∂x_a. -/
theorem pd_cexp3 (c k : ℝ) (a : Fin 4) (x : Pt) :
    pd (fun z : Pt => c * Real.exp (k * z 3)) a x = if a = 3 then c * (k * Real.exp (k * x 3)) else 0 := by
  have h : HasDerivAt (fun s => c * Real.exp (k * s)) (c * (Real.exp (k * x 3) * (k * 1))) (x 3) :=
    (((hasDerivAt_id (x 3)).const_mul k).exp).const_mul c
  rw [pd_comp3 h]
  simp only [mul_one]
  split_ifs <;> ring

theorem ulow_uLin (σ : Fin 4) : ulow flatMetric uLin σ = fun z => if σ = 3 then 1 + z 3 else 0 := by
  funext z
  fin_cases σ <;> simp [ulow, flatMetric, uLin, diagonal_apply]

theorem eqEulerSplit : EqEulerSplit := by
  refine ⟨fun g p ρ u x hg hρ hu σ => split_i hg hρ hu σ,
    fun U g p ρ u x hU hx hsy hd hg hu hN => proj_fluidE hU hx hsy hd hg hu hN,
    fun U g p ρ u hU hC1 hs h1 hN x hx hp hρ hu => split_iii hU hC1 hs h1 hN hx hp hρ hu, ?_, ?_⟩
  · simp [norm58, flatMetric, uLin, diagonal_apply]
  · have hpd : pd (fun z : Pt => 1 + z 3) 3 0 = 1 := by
      rw [pd_comp3 (F := fun s => 1 + s) ((hasDerivAt_id _).const_add 1)]
      simp
    simp [fluidE, gam_flat, pd_const, ulow_uLin, uLin, hpd]

/-! ## (57a) contained in (53); the eleven equations -/

theorem contained_i {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U)
    (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (h1 : ∀ z ∈ U, sqrtg g z = 1) {κ : ℝ} (hκ : κ ≠ 0) {p ρ : Pt → ℝ} {u : Fin 4 → Pt → ℝ}
    (h53 : ∀ y ∈ U, ∀ μ ν, row47 g y μ ν = rhs53 g κ (Tfl g p ρ u) μ ν y) {x : Pt} (hx : x ∈ U) (σ : Fin 4) :
    divT (Tfl g p ρ u) σ x = rhs57a g (Tfl g p ρ u) σ x := by
  have h57 := ((eq57 U g hU hC3 hs h1 κ hκ (Tfl g p ρ u) h53).2 x hx σ).1
  have hd := det_of_sqrtg (h1 x hx)
  have hT : ∀ α β, Tup g (Tfl g p ρ u) α β x = Tup g (Tfl g p ρ u) β α x := fun α β => by
    rw [Tup_Tfl hd, Tup_Tfl hd, T58_symm (hs x hx)]
  have ha := eq57a.2.1 U g (Tfl g p ρ u) x hU hx hs (diff_of_C1 hU (by norm_num) hC3 hx) hd hT σ
  linarith

theorem rhs53_Tfl_symm {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hsy : ∀ μ ν, g y μ ν = g y ν μ) (κ : ℝ)
    (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (μ ν : Fin 4) :
    rhs53 g κ (Tfl g p ρ u) μ ν y = rhs53 g κ (Tfl g p ρ u) ν μ y := by
  simp only [rhs53, Tlow_Tfl hsy, hsy μ ν]
  ring

theorem contained_ii {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U)
    (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (κ : ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) {y : Pt} (hy : y ∈ U) :
    (∀ μ ν, row47 g y μ ν = rhs53 g κ (Tfl g p ρ u) μ ν y) ↔
      ∀ μ ν, μ ≤ ν → row47 g y μ ν = rhs53 g κ (Tfl g p ρ u) μ ν y := by
  constructor
  · intro h μ ν _
    exact h μ ν
  · intro h μ ν
    rcases le_total μ ν with hle | hle
    · exact h μ ν hle
    · rw [row47_symm hU hy hs μ ν, rhs53_Tfl_symm (hs y hy)]
      exact h ν μ hle

/-! ## The field `gF` with the fluid `uF`, `pF`, `rhoF` -/

theorem exp6 (t : ℝ) : Real.exp (6 * t) = Real.exp t ^ 6 := by
  rw [← Real.exp_nat_mul]; norm_num

theorem exp8 (t : ℝ) : Real.exp (8 * t) = Real.exp t ^ 8 := by
  rw [← Real.exp_nat_mul]; norm_num

/-- g_{lβ} of `gF` as c e^{k x₄}: the coefficient. -/
noncomputable def cF (l β : Fin 4) : ℝ := if l = β then ![-1, -1, -1, 1] l else 0

/-- The exponent of g_{ll} of `gF`. -/
noncomputable def kF (l : Fin 4) : ℝ := ![2, 2, 2, -6] l

theorem gF_ce (l β : Fin 4) : (fun w => gF w l β) = fun w : Pt => cF l β * Real.exp (kF l * w 3) := by
  funext w
  by_cases h : l = β
  · subst h; fin_cases l <;> simp [gF, cF, kF]
  · simp [gF, cF, h]

theorem pd_gF (l β δ : Fin 4) (z : Pt) :
    pd (fun w => gF w l β) δ z = if δ = 3 then cF l β * (kF l * Real.exp (kF l * z 3)) else 0 := by
  rw [gF_ce, pd_cexp3]

theorem gF_inv (z : Pt) :
    (gF z)⁻¹ = Matrix.diagonal ![-Real.exp (-2 * z 3), -Real.exp (-2 * z 3), -Real.exp (-2 * z 3),
      Real.exp (6 * z 3)] := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [gF]
  rw [diagonal_mul_diagonal, ← diagonal_one]
  arith_congr
  funext i
  fin_cases i <;> simp [← Real.exp_add]

theorem gup_gF (z : Pt) (a b : Fin 4) :
    gup (gF z) a b = if b = a then ![-Real.exp (-2 * z 3), -Real.exp (-2 * z 3), -Real.exp (-2 * z 3),
      Real.exp (6 * z 3)] b else 0 := by
  rw [gup_apply, gF_inv, diagonal_apply]

theorem gF_det (z : Pt) : (gF z).det = -1 := by
  simp [gF, det_diagonal, Fin.prod_univ_four, ← Real.exp_add]
  ring_nf

theorem sqrtg_gF (z : Pt) : sqrtg gF z = 1 := by
  simp [sqrtg, gF_det]

theorem gF_symm (z : Pt) (μ ν : Fin 4) : gF z μ ν = gF z ν μ := by
  simp only [gF, diagonal_apply]
  by_cases h : μ = ν
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem gF_smooth (μ ν : Fin 4) : ContDiff ℝ ∞ (fun z => gF z μ ν) := by
  rw [gF_ce]
  fun_prop

/-- Γ^τ_{μν} of `gF` as c e^{k x₄}: the coefficient. -/
noncomputable def cGF (μ ν τ : Fin 4) : ℝ :=
  if μ = 3 ∧ ν = 3 ∧ τ = 3 then 3
  else if μ = ν ∧ τ = 3 then -1
  else if (ν = 3 ∧ τ = μ) ∨ (μ = 3 ∧ τ = ν) then -1 else 0

/-- The exponent. -/
noncomputable def kGF (μ ν τ : Fin 4) : ℝ := if μ = ν ∧ μ ≠ 3 ∧ τ = 3 then 8 else 0

theorem gam_gF (μ ν τ : Fin 4) (z : Pt) : Gam45 gF μ ν τ z = cGF μ ν τ * Real.exp (kGF μ ν τ * z 3) := by
  simp only [Gam45, chr23, gup_gF, br, pd_gF, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp [cGF, kGF, cF, kF, Real.exp_neg, exp2, exp6, exp8] <;>
    field_simp
  norm_num

theorem pd_gamF (μ ν α : Fin 4) (z : Pt) :
    pd (fun w => Gam45 gF μ ν α w) α z
      = if α = 3 then cGF μ ν 3 * (kGF μ ν 3 * Real.exp (kGF μ ν 3 * z 3)) else 0 := by
  rw [show (fun w => Gam45 gF μ ν α w) = fun w : Pt => cGF μ ν α * Real.exp (kGF μ ν α * w 3) from
    funext fun w => gam_gF μ ν α w, pd_cexp3]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- The left side of the first row of (53) for `gF`: diag(−6e^{8x₄}, −6e^{8x₄}, −6e^{8x₄}, 12). -/
theorem row47_gF (z : Pt) (μ ν : Fin 4) :
    row47 gF z μ ν = if μ = ν then ![-6 * Real.exp (8 * z 3), -6 * Real.exp (8 * z 3), -6 * Real.exp (8 * z 3),
      12] μ else 0 := by
  simp only [row47, pd_gamF]
  simp only [gam_gF, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [cGF, kGF, exp8] <;> ring

theorem ulow_gF (σ : Fin 4) (z : Pt) : ulow gF uF σ z = if σ = 3 then Real.exp (-3 * z 3) else 0 := by
  fin_cases σ <;> simp [ulow, gF, uF, diagonal_apply, ← Real.exp_add]
  ring_nf

theorem Tfl_gF (κ : ℝ) (α σ : Fin 4) (z : Pt) :
    Tfl gF (pF κ) (rhoF κ) uF α σ z = if α = σ then ![9, 9, 9, 3] α * Real.exp (6 * z 3) / κ else 0 := by
  simp only [Tfl, ulow_gF, pF, rhoF, uF]
  fin_cases α <;> fin_cases σ <;> simp <;> ring_nf
  rw [Real.exp_neg]
  field_simp
  ring

theorem rhs53_gF (κ : ℝ) (hκ : κ ≠ 0) (z : Pt) (μ ν : Fin 4) :
    rhs53 gF κ (Tfl gF (pF κ) (rhoF κ) uF) μ ν z = if μ = ν then ![-6 * Real.exp (8 * z 3),
      -6 * Real.exp (8 * z 3), -6 * Real.exp (8 * z 3), 12] μ else 0 := by
  simp only [rhs53, Tlow, laue, Tfl_gF, gF, diagonal_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [Real.exp_neg, exp2, exp6, exp8] <;> field_simp <;> ring1

theorem norm58_gF (z : Pt) : norm58 gF uF z = 1 := by
  simp [norm58, gF, uF, diagonal_apply, ← Real.exp_add]
  ring_nf

theorem gF_C (n : WithTop ℕ∞) (μ ν : Fin 4) : ContDiff ℝ n (fun z => gF z μ ν) := by
  rw [gF_ce]
  fun_prop

theorem uF_diff (α : Fin 4) (z : Pt) : DifferentiableAt ℝ (uF α) z := by
  show DifferentiableAt ℝ (fun z : Pt => if α = 3 then Real.exp (3 * z 3) else 0) z
  by_cases h : α = 3
  · simp only [h, ite_true]; fun_prop
  · simp only [h, ite_false]; fun_prop

theorem eqContained812 : EqContained812 := by
  refine ⟨fun U g hU hC3 hs h1 κ hκ p ρ u h53 x hx σ => contained_i hU hC3 hs h1 hκ h53 hx σ,
    fun U g hU hs κ p ρ u y hy => contained_ii hU hs κ p ρ u hy, fun κ hκ => ?_⟩
  have h53 : ∀ z μ ν, row47 gF z μ ν = rhs53 gF κ (Tfl gF (pF κ) (rhoF κ) uF) μ ν z := fun z μ ν => by
    rw [row47_gF, rhs53_gF κ hκ]
  refine ⟨gF_C ∞, gF_symm, sqrtg_gF, norm58_gF, h53, fun z => ?_⟩
  have h57 : ∀ σ, divT (Tfl gF (pF κ) (rhoF κ) uF) σ z = rhs57a gF (Tfl gF (pF κ) (rhoF κ) uF) σ z := fun σ =>
    contained_i isOpen_univ (fun μ ν => (gF_C 3 μ ν).contDiffOn) (fun y _ => gF_symm y) (fun y _ => sqrtg_gF y) hκ
      (fun y _ => h53 y) (Set.mem_univ z) σ
  have hp : DifferentiableAt ℝ (pF κ) z := by unfold pF; fun_prop
  have hρ : DifferentiableAt ℝ (rhoF κ) z := by unfold rhoF; fun_prop
  have hs := (split_iii isOpen_univ (fun μ ν => (gF_C 1 μ ν).contDiffOn) (fun y _ => gF_symm y)
    (fun y _ => sqrtg_gF y) (fun y _ => norm58_gF y) (Set.mem_univ z) hp hρ (fun α => uF_diff α z)).1 h57
  refine ⟨?_, ?_, hs.1, hs.2⟩
  · simp [pF, hκ, (Real.exp_pos _).ne']
  · simp [rhoF, hκ, (Real.exp_pos _).ne']

/-! ## Further lemmas -/

theorem Gup1_01 : Gup1 0 1 = 1 := by simp [Gup1]

theorem Gup1_10 : Gup1 1 0 = 0 := by simp [Gup1]

theorem Gup1Inv_01 : Gup1Inv 0 1 = -1 := by simp [Gup1Inv]

theorem Gup1Inv_10 : Gup1Inv 1 0 = 0 := by simp [Gup1Inv]

/-- For `Eq58`: the symmetry of g cannot be dropped from it without replacement. For the constant metric `Gup1` of leg
32 (det 1, not symmetric), p = 1 and ϱ = 0, T^{12} = 0 and T^{21} = 1. -/
theorem eq58_needs_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    ∀ α β, T58 g p ρ u α β x = T58 g p ρ u β α x := by
  intro h
  have h1 := h (fun _ => Gup1) (fun _ => 1) (fun _ => 0) (fun _ _ => 0) 0 0 1
  simp only [T58, gup_apply, Gup1_inv, Gup1Inv_10, Gup1Inv_01] at h1
  norm_num at h1

/-- For `Eq58a`: the symmetry of g cannot be dropped from its second clause without replacement. For `Gup1`, p = 1 and ϱ
= 0, g_{1α} g_{2β} T^{αβ} = −1 and g_{2α} g_{1β} T^{αβ} = 0. -/
theorem eq58a_needs_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    ∀ μ ν, low58 g p ρ u μ ν x = low58 g p ρ u ν μ x := by
  intro h
  have hd : ((fun _ : Pt => Gup1) 0).det ≠ 0 := by simp [Gup1_det]
  have h1 := h (fun _ => Gup1) (fun _ => 1) (fun _ => 0) (fun _ _ => 0) 0 0 1
  rw [low58_eq (g := fun _ => Gup1) (x := 0) hd, low58_eq (g := fun _ => Gup1) (x := 0) hd] at h1
  simp only [Gup1_01, Gup1_10, mul_zero, add_zero] at h1
  norm_num at h1

/-- For `Eq58b`: the symmetry of g cannot be dropped from its second clause without replacement. For `Gup1`, p = 0, ϱ =
1 and the constant dx/ds = (1, 0, 0, 0), T_{12} of (58b) is 1 and g_{1α} g_{2β} T^{αβ} is 0. -/
theorem eq58b_needs_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    (g x).det ≠ 0 → ∀ μ ν, Tlow g (Tfl g p ρ u) μ ν x = low58 g p ρ u μ ν x := by
  intro h
  have hd : ((fun _ : Pt => Gup1) 0).det ≠ 0 := by simp [Gup1_det]
  have h1 := h (fun _ => Gup1) (fun _ => 0) (fun _ => 1) (fun α _ => if α = 0 then 1 else 0) 0 hd 0 1
  rw [low58_eq (g := fun _ => Gup1) (x := 0) hd] at h1
  simp [Tlow, Tfl, ulow, Gup1] at h1

/-- The field g_{μν} = diag(−1, −1, 0, 1) at every point, with det g = 0. -/
noncomputable def gDeg : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun _ => Matrix.diagonal ![-1, -1, 0, 1]

/-- The constant array dx/ds = (0, 0, 0, 1). -/
noncomputable def uE4 : Fin 4 → Pt → ℝ := fun α _ => if α = 3 then 1 else 0

/-- Lean's g^{μν} (leg 24's `gup`, cofactor over determinant) is 0 where det g = 0. -/
theorem gup_gDeg (z : Pt) (μ ν : Fin 4) : gup (gDeg z) μ ν = 0 := by
  have hd : (gDeg z).det = 0 := by simp [gDeg, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [gup, hd]

theorem gDeg_symm (z : Pt) (μ ν : Fin 4) : gDeg z μ ν = gDeg z ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [gDeg]

/-- For `Eq58a`: det g ≠ 0 cannot be dropped from its first clause without replacement, with Lean's g^{αβ}, which is 0
where det g = 0. For `gDeg`, p = 1 and ϱ = 0, g_{4α} g_{4β} T^{αβ} = 0 while −g_{44} p = −1. -/
theorem eq58a_needs_det : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    ∀ μ ν, low58 g p ρ u μ ν x = -g x μ ν * p x + ulow g u μ x * ulow g u ν x * ρ x := by
  intro h
  have h1 := h gDeg (fun _ => 1) (fun _ => 0) (fun _ _ => 0) 0 3 3
  simp only [low58, T58, gup_gDeg] at h1
  simp [gDeg] at h1

/-- For `Eq58b`: det g ≠ 0 cannot be dropped from its first two clauses without replacement (the symmetry of g kept in
the second), with Lean's g^{αβ}, which is 0 where det g = 0. For `gDeg`, p = 0, ϱ = 1 and dx/ds = (0, 0, 0, 1) (`uE4`),
for which g_{αβ} dx_α/ds dx_β/ds = 1, T^{44} of (58b) is 0 and T^{44} of (58) is 1; for p = 1 and ϱ = 0, T_{44} of (58b)
is −1 and g_{4α} g_{4β} T^{αβ} is 0. -/
theorem eq58b_needs_det :
    (¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt), norm58 g u x = 1 →
      ∀ α β, Tup g (Tfl g p ρ u) α β x = T58 g p ρ u α β x)
    ∧ ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
      (∀ μ ν, g x μ ν = g x ν μ) → ∀ μ ν, Tlow g (Tfl g p ρ u) μ ν x = low58 g p ρ u μ ν x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hn : norm58 gDeg uE4 0 = 1 := by simp [norm58, gDeg, uE4]
    have h1 := h gDeg (fun _ => 0) (fun _ => 1) uE4 0 hn 3 3
    simp [Tup, T58, gup_gDeg, uE4] at h1
  · have h1 := h gDeg (fun _ => 1) (fun _ => 0) (fun _ _ => 0) 0 (gDeg_symm 0) 3 3
    simp only [Tlow, Tfl, low58, T58, gup_gDeg] at h1
    simp [gDeg] at h1

/-- |x₁| (Lean's x₀) is not differentiable at the origin: along the line t ↦ (t, 0, 0, 0) it is |t|. -/
theorem abs0_not_diff : ¬ DifferentiableAt ℝ (fun z : Pt => |z 0|) 0 := by
  intro h
  have hL : DifferentiableAt ℝ (fun t : ℝ => (fun i : Fin 4 => if i = 0 then t else 0 : Pt)) 0 := by
    rw [differentiableAt_pi]
    intro i
    by_cases hi : i = 0
    · simp only [hi, ite_true]; fun_prop
    · simp only [hi, ite_false]; fun_prop
  have hL0 : (fun i : Fin 4 => if i = 0 then (0 : ℝ) else 0 : Pt) = 0 := by funext i; simp
  rw [← hL0] at h
  have hc := h.comp (0 : ℝ) hL
  apply not_differentiableAt_abs_zero
  convert hc using 1
  funext t
  simp

theorem Tfl_abs3 : Tfl flatMetric (fun z => |z 0|) (fun _ => 1) uLin 3 3 = fun z => -|z 0| + (1 + z 3) * (1 + z 3) := by
  funext z
  simp only [Tfl, ulow_uLin, uLin]
  simp

theorem Tfl_abs (α : Fin 4) (hα : α ≠ 3) : Tfl flatMetric (fun z => |z 0|) (fun _ => 1) uLin α 3 = fun _ => 0 := by
  funext z
  simp [Tfl, ulow_uLin, uLin, hα]

/-- For `EqEuler811`: under Lean's `pd`, the Fréchet derivative, 0 at a point where the function is not differentiable,
the differentiability of p cannot be dropped from its first clause without replacement. In the field (4) with ϱ = 1,
dx/ds = (0, 0, 0, 1 + x₄) (`uLin`) and p = |x₁|, at the origin T_4^4 of (58b) is −|x₁| + (1 + x₄)², not differentiable
there, so ∂T_4^α/∂x_α + Γ^α_{4β} T_α^β is 0, while `fluidR` at σ = 4 is 2. With the partial derivative along x₄ alone
the identity holds there (∂|x₁|/∂x₄ = 0): the failure is one of the total `pd`. -/
theorem euler_needs_diff_p : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → DifferentiableAt ℝ ρ x → (∀ α, DifferentiableAt ℝ (u α) x) →
    ∀ σ, divT (Tfl g p ρ u) σ x - rhs57a g (Tfl g p ρ u) σ x = fluidR g p ρ u σ x - (∑ α, Gam45 g σ α α x) * p x := by
  intro h
  have hu : ∀ α, DifferentiableAt ℝ (uLin α) 0 := fun α => by
    show DifferentiableAt ℝ (fun z : Pt => if α = 3 then 1 + z 3 else 0) 0
    by_cases hα : α = 3
    · simp only [hα, ite_true]; fun_prop
    · simp only [hα, ite_false]; fun_prop
  have h1 := h flatMetric (fun z => |z 0|) (fun _ => 1) uLin 0 (fun μ ν => differentiableAt_const _)
    (differentiableAt_const _) hu 3
  have hnd : ¬ DifferentiableAt ℝ (Tfl flatMetric (fun z => |z 0|) (fun _ => 1) uLin 3 3) 0 := by
    intro hd
    rw [Tfl_abs3] at hd
    have hq : DifferentiableAt ℝ (fun z : Pt => (1 + z 3) * (1 + z 3)) 0 := by fun_prop
    apply abs0_not_diff
    convert (hd.sub hq).neg using 1
    funext z
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring
  have hpd3 : pd (Tfl flatMetric (fun z => |z 0|) (fun _ => 1) uLin 3 3) 3 0 = 0 := by
    simp [pd, fderiv_zero_of_not_differentiableAt hnd]
  have hpdp : pd (fun z : Pt => |z 0|) 3 0 = 0 := by
    simp [pd, fderiv_zero_of_not_differentiableAt abs0_not_diff]
  have hq : pd (fun z : Pt => (1 + z 3) * (1 + z 3)) 3 0 = 2 := by
    have h2 : HasDerivAt (fun s : ℝ => (1 + s) * (1 + s)) 2 ((0 : Pt) 3) :=
      (((hasDerivAt_id' _).const_add 1).fun_mul ((hasDerivAt_id' _).const_add 1)).congr_deriv (by
        rw [Pi.zero_apply]; norm_num)
    rw [pd_comp3 (F := fun s => (1 + s) * (1 + s)) h2, if_pos rfl]
  have hdiv : divT (Tfl flatMetric (fun z => |z 0|) (fun _ => 1) uLin) 3 0 = 0 := by
    simp only [divT, Fin.sum_univ_four]
    rw [Tfl_abs 0 (by decide), Tfl_abs 1 (by decide), Tfl_abs 2 (by decide), hpd3]
    simp [pd_const']
  simp only [hdiv, rhs57a, fluidR, gam_flat, ulow_uLin, uLin, hpdp, Fin.sum_univ_four] at h1
  simp [pd_const'] at h1
  linarith [hq]

/-- The field g_{μν} = diag(0, −1, −1, e^{2x₄}) (Lean's x₃ for Einstein's x₄), with det g = 0 at every point. -/
noncomputable def gSing : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![0, -1, -1, Real.exp (2 * z 3)]

/-- The array dx/ds = (0, 0, 0, e^{−x₄}) (Lean's x₃ for Einstein's x₄). -/
noncomputable def uSing : Fin 4 → Pt → ℝ := fun α z => if α = 3 then Real.exp (-z 3) else 0

theorem gup_gSing (z : Pt) (μ ν : Fin 4) : gup (gSing z) μ ν = 0 := by
  have hd : (gSing z).det = 0 := by simp [gSing, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [gup, hd]

theorem ulow_gSing (σ : Fin 4) : ulow gSing uSing σ = fun z => if σ = 3 then Real.exp (z 3) else 0 := by
  funext z
  fin_cases σ <;> simp [ulow, gSing, uSing, ← Real.exp_add]
  ring_nf

/-- For `EqEulerSplit`: det g ≠ 0 cannot be dropped from its second clause without replacement, with Lean's g^{αβ},
which is 0 where det g = 0. The field `gSing` = diag(0, −1, −1, e^{2x₄}) is symmetric with det g = 0 everywhere; with
dx/ds = (0, 0, 0, e^{−x₄}) (`uSing`), g_{αβ} dx_α/ds dx_β/ds = 1 everywhere, and for p = 0, ϱ = 1, dx_σ/ds `fluidE`,
summed over σ, is e^{−x₄}, 1 at the origin. -/
theorem split_needs_det : ¬ ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ)
    (x : Pt), IsOpen U → x ∈ U → (∀ μ ν, g x μ ν = g x ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) →
    (∀ α, DifferentiableAt ℝ (u α) x) → (∀ y ∈ U, norm58 g u y = 1) → ∑ σ, u σ x * fluidE g p ρ u σ x = 0 := by
  intro h
  have hs : ∀ μ ν, gSing 0 μ ν = gSing 0 ν μ := fun μ ν => by fin_cases μ <;> fin_cases ν <;> simp [gSing]
  have hg : ∀ μ ν, DifferentiableAt ℝ (fun z => gSing z μ ν) 0 := fun μ ν => by
    fin_cases μ <;> fin_cases ν <;> simp [gSing]
    fun_prop
  have hu : ∀ α, DifferentiableAt ℝ (uSing α) 0 := fun α => by
    show DifferentiableAt ℝ (fun z : Pt => if α = 3 then Real.exp (-z 3) else 0) 0
    by_cases hα : α = 3
    · simp only [hα, ite_true]; fun_prop
    · simp only [hα, ite_false]; fun_prop
  have hN : ∀ y ∈ (Set.univ : Set Pt), norm58 gSing uSing y = 1 := fun y _ => by
    simp [norm58, gSing, uSing, ← Real.exp_add]
    ring_nf
  have h1 := h Set.univ gSing (fun _ => 0) (fun _ => 1) uSing 0 isOpen_univ trivial hs hg hu hN
  have hG : ∀ μ ν τ z, Gam45 gSing μ ν τ z = 0 := fun μ ν τ z => by simp [Gam45, chr23, gup_gSing]
  have hpe : pd (fun z : Pt => Real.exp (z 3)) 3 0 = 1 := by
    rw [pd_comp3 (F := Real.exp) (Real.hasDerivAt_exp _)]
    simp
  simp only [fluidE, hG, ulow_gSing, uSing, Fin.sum_univ_four] at h1
  simp [pd_const', hpe] at h1

/-- For `EqContained812`: κ ≠ 0 cannot be dropped from its first clause without replacement. With κ = 0 the field (4)
satisfies the first row of (53) everywhere for every fluid (both sides 0, leg 31's `row47_flat`); for p = 0, ϱ = x₄
(Lean's x₃) and dx/ds = (0, 0, 0, 1) (`uE4`), T_4^α of (58b) is δ^α_4 x₄, so ∂T_4^α/∂x_α = 1, while the right side of
(57a) is 0. -/
theorem contained_needs_kappa : ¬ ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, sqrtg g y = 1) →
    ∀ (κ : ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ), (∀ y ∈ U, ∀ μ ν, row47 g y μ ν = rhs53 g κ (Tfl g p ρ u) μ ν y) →
      ∀ x ∈ U, ∀ σ, divT (Tfl g p ρ u) σ x = rhs57a g (Tfl g p ρ u) σ x := by
  intro h
  have h1 := h Set.univ flatMetric isOpen_univ (fun μ ν => contDiffOn_const) (fun y _ => flat_symm y)
    (fun y _ => sqrtg_flat y) 0 (fun _ => 0) (fun z => z 3) uE4 (fun y _ μ ν => by rw [row47_flat]; simp [rhs53])
    0 trivial 3
  have hT : ∀ α, Tfl flatMetric (fun _ => 0) (fun z => z 3) uE4 α 3 = fun z => (if α = 3 then 1 else 0) * z 3 :=
    fun α => by
      funext z
      fin_cases α <;> simp [Tfl, ulow, flatMetric, uE4]
  simp only [divT, rhs57a, gam_flat, hT, pd_cmul, pd_coord', Fin.sum_univ_four] at h1
  simp at h1

/-- For `EqContained812`: its first clause holds for every array T^α_σ, not only for (58b). Where g is C³ and symmetric
with √−g = 1 on an open set U and κ ≠ 0, every T for which the first row of (53) holds at every point of U satisfies
(57a) at every point of U for every σ: (53) forces T^{αβ} symmetric (leg 32's `eqTSymForced`), and leg 34's `eq57` with
the second clause of its `eq57a` gives (57a). -/
theorem contained_general {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U)
    (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (h1 : ∀ z ∈ U, sqrtg g z = 1) {κ : ℝ} (hκ : κ ≠ 0) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (h53 : ∀ y ∈ U, ∀ μ ν, row47 g y μ ν = rhs53 g κ T μ ν y) {x : Pt} (hx : x ∈ U) (σ : Fin 4) :
    divT T σ x = rhs57a g T σ x := by
  have h57 := ((eq57 U g hU hC3 hs h1 κ hκ T h53).2 x hx σ).1
  have hd := det_of_sqrtg (h1 x hx)
  have hT := ((eqTSymForced U g x hU hx hs).2 hd κ hκ T (h53 x hx)).2
  have ha := eq57a.2.1 U g T x hU hx hs (diff_of_C1 hU (by norm_num) hC3 hx) hd hT σ
  linarith

/-- For `EqContained812`: its second clause uses the form (58b). For an arbitrary array it fails: in the field (4) with
κ = 1 and the constant T^α_σ whose one nonzero entry is T^1_2 = 1, the first row of (53) holds for μ ≤ ν (both sides 0)
and fails at (μ, ν) = (2, 1), where its right side is 1. -/
theorem ten_needs_fluid : ¬ ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ y ∈ U,
      ((∀ μ ν, row47 g y μ ν = rhs53 g κ T μ ν y) ↔ ∀ μ ν, μ ≤ ν → row47 g y μ ν = rhs53 g κ T μ ν y) := by
  intro h
  have h1 := (h Set.univ flatMetric isOpen_univ (fun y _ => flat_symm y) 1
    (fun α σ _ => if α = 0 ∧ σ = 1 then 1 else 0) 0 trivial).2 (fun μ ν hμν => by
      rw [row47_flat]
      fin_cases μ <;> fin_cases ν <;> simp_all [rhs53, Tlow, laue, flatMetric, Fin.sum_univ_four]) 1 0
  rw [row47_flat] at h1
  simp [rhs53, Tlow, laue, flatMetric] at h1

end Einstein1916.Grundlage
