import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs36
import EinsteinFormal.Grundlage1916.Statements37
import EinsteinFormal.Nov1915.Proofs8

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 21, leg 37

The fourteen Props of `Statements37.lean`.

* The kernel of every first-order clause: ε ↦ ε F(ε) has the derivative F(0) at 0 when F is continuous at 0, through
  the slope at 0 (`hasDerivAt_mul_self`, `hasDerivAt_of_eq_mul`); F need not be differentiable.
* The family (4) + ε h: ∂g_{ab}/∂x_c = ε ∂h_{ab}/∂x_c and [μν, α] = ε [μν, α] of h for every h, with no regularity
  (`fderiv_const_add` and leg 33's `pd_cmul`; `pd_gfam`, `br_gfam`); Γ^τ_{μν} = ε GF, GF = −Σ_α g^{τα}(ε) [μν, α] of h
  (`Gam45_gfam`), continuous in ε at 0 because g^{μν} is, by leg 29's `contDiffAt_inv4` at det (4) = −1 (`contAt_gup`,
  `contAt_GF`), and ∓[μν, τ] at ε = 0 (`GF_flat_val`).
* p. 817: the right side of (46) as ε RF (`rhs46_gfam`); with the velocities fixed its derivative is RF(0)
  (`hasDerivAt_rhs46_fixed`), with `slowU w ε` that of Γ^τ_44 alone (`hasDerivAt_rhs46`); the brackets of hX (`pd_hX`,
  `br_hX`) for the control of `eqGam817`; [44, τ] by its definition (`br33`); `eqBr817`, `eq67`; `eqOnlyG44` through
  `eq67` and `pd_eq_of_eventuallyEq` for fields that agree near the point, with hT and the zero field.
* p. 816: the quadratic form of (4) (`quad_flat`) and `slowU w 1` (`slowU_one`); `eqComp816`, the positive root unique
  and V ↦ V/√(1 − |V|²) the inverse of the ratios; `eqVPrinted816` row by row; `eqSecond816` through the derivative of
  √(1 + ε²|w|²) at 0 and 1 ≤ u₄ ≤ 1 + ε²|w|²/2.
* T_44 = ϱ = T: T^α_σ along the family as ε TF (`Tfam_eq`), TF continuous (`cont_ulow`, `cont_TF`) and the dust tensor
  at ε = 0 (`TF_zero`); `eqT817`.
* p. 818: the first row of (47) along the family as ε(Σ_α ∂GF/∂x_α + ε Σ GF GF) (`row47_gfam`); ∂GF/∂x_α at y
  continuous in ε where h is C² at y, through the joint C¹ of (ε, z) ↦ GF (leg 29's `contDiffAt_inv4` on ℝ × Pt and
  `contDiffAt_br1`) and `ContDiffAt.fderiv` (`contAt_pdGF`, `hasDerivAt_row47`); `eqBr818`; for static h,
  [44, α] = −½ ∂h_44/∂x_α (`br33_static`) and Δ along the family (`lap3_gfam`); `eqDelta818`; the right side of (53)
  at 44 through `eqT817` (`hasDerivAt_rhs53`); `eq68` by the uniqueness of the derivative.
* (68a): Δ of functions that agree near the point (`pd2_congr`, `lap3_congr`); the polynomial inside the ball
  (`pd_sq_coord`, `pd_q`, `pd2_q`, `pd2_affine`, `lap3_inside`); k/r outside, through leg 8's `pd_radial` and
  `radial_div` with F(r) = −k/r³ (`lap3_inv_rr`); `eq68a`.
* (69) and p. 807: `eq69` with 3.141592 < π < 3.141593 (Mathlib's `Real.pi_gt_d6`, `Real.pi_lt_d6`); `eqPoisson807`
  by cancellation (`mul_eq_left₀`).
* Further lemmas: for τ = 4 the right side of (46) is not d²x₄/dt² in first order (h_44 = x₄, `eq67_temporal_not_dt`);
  `slowU w ε` is normalized in (4), g(ε)(u, u) = 1 + ε h(u, u) (`quad_slowU_gfam`); ∂h/∂x₄ = 0 at the point alone does
  not give the Δ row (h_14 = h_41 = x₁x₄, `eqDelta818_needs_static_near`); every Γ^τ_{μν} is O(ε) with an O(ε²)
  remainder (`diffAt_GF`, `Gam45_gfam_isBigO`); the family need not have √−g = 1 (h_44 = 1, `sqrtg_gfam_h44oner`).
-/

open Einstein1915.Nov4 (Pt pd pd2 br pd_eq_of_eventuallyEq pd_add pd_sub pd_neg pd_sum pd_const pd_const_mul pd_mul
  pd2_comm differentiableAt_pd)
open Einstein1915.Nov18 (rr rr_sq contDiffAt_rr continuous_rr pd_radial radial_div xs pd_xs_self)
open Matrix Finset Filter Topology Asymptotics
open scoped ContDiff

namespace Einstein1916.Grundlage

/-! ## The kernel: ε F(ε) with F continuous at 0 has the derivative F(0) at 0 -/

theorem hasDerivAt_mul_self {F : ℝ → ℝ} (hF : ContinuousAt F 0) : HasDerivAt (fun ε => ε * F ε) (F 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add, zero_mul, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ ht]

theorem hasDerivAt_of_eq_mul {f F : ℝ → ℝ} (hf : ∀ ε, f ε = ε * F ε) (hF : ContinuousAt F 0) :
    HasDerivAt f (F 0) 0 := by
  have e : f = fun ε => ε * F ε := funext hf
  rw [e]; exact hasDerivAt_mul_self hF

/-! ## The family (4) + ε h -/

theorem flat_apply (z : Pt) (a b : Fin 4) :
    flatMetric z a b = if a = b then (![-1, -1, -1, 1] : Fin 4 → ℝ) a else 0 := by
  simp [flatMetric, Matrix.diagonal_apply]

theorem gfam_apply (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (z : Pt) (a b : Fin 4) :
    gfam h ε z a b = flatMetric z a b + ε * h z a b := by
  simp [gfam]

theorem gfam_zero (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) : gfam h 0 = flatMetric := by
  funext z; simp [gfam]

theorem pd_gfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (a b c : Fin 4) :
    pd (fun z => gfam h ε z a b) c = fun z => ε * pd (fun z => h z a b) c z := by
  funext y
  have e : (fun z => gfam h ε z a b) =
      fun z => (Matrix.diagonal ![-1, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℝ) a b + ε * h z a b := by
    funext z; simp [gfam, flatMetric]
  rw [e]
  simp only [pd, fderiv_const_add]
  exact pd_cmul ε (fun z => h z a b) c y

theorem pd_gfam_apply (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (a b c : Fin 4) (y : Pt) :
    pd (fun z => gfam h ε z a b) c y = ε * pd (fun z => h z a b) c y := by
  rw [pd_gfam]

theorem br_gfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (μ ν α : Fin 4) (y : Pt) :
    br (gfam h ε) μ ν α y = ε * br h μ ν α y := by
  simp only [Einstein1915.Nov4.br, pd_gfam_apply]; ring

theorem flat_inv (z : Pt) : (flatMetric z)⁻¹ = flatMetric z := flat_inv0

theorem gup_flat (z : Pt) (τ α : Fin 4) : gup (flatMetric z) τ α = flatMetric z τ α := by
  rw [gup_apply, flat_inv]; fin_cases τ <;> fin_cases α <;> simp [flatMetric]

theorem contAt_gup (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (τ α : Fin 4) :
    ContinuousAt (fun ε => gup (gfam h ε y) τ α) 0 := by
  simp only [gup_apply]
  have hF : ∀ i j, ContDiffAt ℝ 0 (fun ε : ℝ => gfam h ε y i j) 0 := fun i j => by
    simp only [gfam_apply]; fun_prop
  have hd : (gfam h 0 y).det ≠ 0 := by rw [gfam_zero]; exact det_flat y
  exact (contDiffAt_inv4 hF hd α τ).continuousAt

/-- Γ^τ_{μν} along the family is ε times −Σ_α g^{τα}(ε) [μν, α] of h. -/
noncomputable def GF (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) (y : Pt) (ε : ℝ) : ℝ :=
  -∑ α, gup (gfam h ε y) τ α * br h μ ν α y

theorem Gam45_gfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (μ ν τ : Fin 4) (y : Pt) :
    Gam45 (gfam h ε) μ ν τ y = ε * GF h μ ν τ y ε := by
  simp only [Gam45, chr23, br_gfam, GF, mul_neg, Finset.mul_sum]
  arith_congr; exact Finset.sum_congr rfl fun α _ => by ring

theorem contAt_GF (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) (y : Pt) :
    ContinuousAt (GF h μ ν τ y) 0 := by
  unfold GF
  have : ContinuousAt (fun ε => ∑ α, gup (gfam h ε y) τ α * br h μ ν α y) 0 := by
    simp only [Fin.sum_univ_four]
    exact (((contAt_gup h y τ 0).mul continuousAt_const).add ((contAt_gup h y τ 1).mul continuousAt_const)).add
      ((contAt_gup h y τ 2).mul continuousAt_const) |>.add ((contAt_gup h y τ 3).mul continuousAt_const)
  exact this.neg

theorem GF_zero (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) (y : Pt) :
    GF h μ ν τ y 0 = -(flatMetric y τ τ * br h μ ν τ y) := by
  simp only [GF, gfam_zero, gup_flat, flat_apply]
  fin_cases τ <;> simp

theorem Gam45_flat (μ ν τ : Fin 4) (y : Pt) (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) :
    Gam45 (gfam h 0) μ ν τ y = 0 := by
  rw [Gam45_gfam]; ring

theorem contAt_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ} (hf : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun ε => ∑ i ∈ s, f i ε) x :=
  tendsto_finsetSum s fun i _ => hf i

theorem cont_gfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (a b : Fin 4) :
    Continuous (fun ε => gfam h ε y a b) := by
  simp only [gfam_apply]; fun_prop

/-! ## The velocities (εw, u₄) -/

theorem u4_zero (w : Fin 3 → ℝ) : u4 w 0 = 1 := by simp [u4]

theorem cont_slowU (w : Fin 3 → ℝ) (μ : Fin 4) : Continuous (fun ε => slowU w ε μ) := by
  fin_cases μ <;> simp [slowU, u4] <;> fun_prop

theorem slowU_zero (w : Fin 3 → ℝ) (μ : Fin 4) : slowU w 0 μ = if μ = 3 then 1 else 0 := by
  fin_cases μ <;> simp [slowU, u4_zero]

/-! ## The right side of (46) along the family -/

/-- The right side of (46) along the family, divided by ε. -/
noncomputable def RF (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y u : Pt) (τ : Fin 4) (ε : ℝ) : ℝ :=
  ∑ μ, ∑ ν, GF h μ ν τ y ε * u μ * u ν

theorem rhs46_gfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y u : Pt) (τ : Fin 4) (ε : ℝ) :
    rhs46 (gfam h ε) y u τ = ε * RF h y u τ ε := by
  unfold rhs46 RF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Gam45_gfam]; ring

theorem hasDerivAt_Gam45 (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) (y : Pt) :
    HasDerivAt (fun ε => Gam45 (gfam h ε) μ ν τ y) (GF h μ ν τ y 0) 0 :=
  hasDerivAt_of_eq_mul (fun ε => Gam45_gfam h ε μ ν τ y) (contAt_GF h μ ν τ y)

/-- With the velocities fixed (not scaled with ε). -/
theorem hasDerivAt_rhs46_fixed (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y u : Pt) (τ : Fin 4) :
    HasDerivAt (fun ε => rhs46 (gfam h ε) y u τ) (RF h y u τ 0) 0 := by
  refine hasDerivAt_of_eq_mul (fun ε => rhs46_gfam h y u τ ε) ?_
  exact contAt_sum _ fun μ => contAt_sum _ fun ν =>
    ((contAt_GF h μ ν τ y).mul continuousAt_const).mul continuousAt_const

/-- With the velocities `slowU w ε`: the first-order part is that of Γ^τ_44. -/
theorem hasDerivAt_rhs46 (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (w : Fin 3 → ℝ) (τ : Fin 4) :
    HasDerivAt (fun ε => rhs46 (gfam h ε) y (slowU w ε) τ) (GF h 3 3 τ y 0) 0 := by
  have e : ∀ ε, rhs46 (gfam h ε) y (slowU w ε) τ = ε * ∑ μ, ∑ ν, GF h μ ν τ y ε * slowU w ε μ * slowU w ε ν :=
    fun ε => rhs46_gfam h y (slowU w ε) τ ε
  have hc : ContinuousAt (fun ε => ∑ μ, ∑ ν, GF h μ ν τ y ε * slowU w ε μ * slowU w ε ν) 0 :=
    contAt_sum _ fun μ => contAt_sum _ fun ν =>
      ((contAt_GF h μ ν τ y).mul (cont_slowU w μ).continuousAt).mul (cont_slowU w ν).continuousAt
  have := hasDerivAt_of_eq_mul e hc
  simpa [slowU_zero, Fin.sum_univ_four] using this

theorem GF33_zero (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (τ : Fin 4) (y : Pt) :
    GF h 3 3 τ y 0 = -∑ α, gup (flatMetric y) τ α * br h 3 3 α y := by
  simp only [GF, gfam_zero]

theorem GF_flat_val (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) (y : Pt) :
    GF h μ ν τ y 0 = if τ = 3 then -br h μ ν τ y else br h μ ν τ y := by
  rw [GF_zero]; fin_cases τ <;> simp [flat_apply]

/-! ## p. 817 -/

theorem pd_hX (a b c : Fin 4) (x : Pt) :
    pd (fun z => hX z a b) c x = if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0 := by
  by_cases hab : a = 0 ∧ b = 0
  · have e : (fun z => hX z a b) = fun z : Pt => z 0 := by funext z; simp [hX, hab]
    rw [e, pd_coord']; simp [hab, eq_comm]
  · have e : (fun z => hX z a b) = fun _ : Pt => (0 : ℝ) := by funext z; simp [hX, hab]
    rw [e, pd_const]
    have hn : ¬(a = 0 ∧ b = 0 ∧ c = 0) := fun h' => hab ⟨h'.1, h'.2.1⟩
    simp [hn]

theorem br_hX (μ ν α : Fin 4) (x : Pt) : br hX μ ν α x = if μ = 0 ∧ ν = 0 ∧ α = 0 then 1 / 2 else 0 := by
  simp only [Einstein1915.Nov4.br, pd_hX]
  fin_cases μ <;> fin_cases ν <;> fin_cases α <;> norm_num

theorem eqGam817 : EqGam817 := by
  refine ⟨fun h μ ν τ y => Gam45_flat μ ν τ y h, fun h y w τ => ?_, ?_, ?_⟩
  · rw [← GF33_zero]; exact ⟨hasDerivAt_rhs46 h y w τ, hasDerivAt_Gam45 h 3 3 τ y⟩
  · have := hasDerivAt_rhs46_fixed hX 0 (slowU ![1, 0, 0] 1) 0
    convert this using 1
    simp [RF, GF_flat_val, br_hX, Fin.sum_univ_four, slowU]
  · have := hasDerivAt_Gam45 hX 3 3 0 0
    convert this using 1
    simp [GF_flat_val, br_hX]

theorem eqBr817 : EqBr817 := by
  intro h y w
  refine ⟨fun τ hτ => ?_, ?_⟩
  · have := hasDerivAt_rhs46 h y w τ
    simpa [GF_flat_val, hτ] using this
  · have := hasDerivAt_rhs46 h y w 3
    simpa [GF_flat_val] using this

theorem br33 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (τ : Fin 4) (y : Pt) :
    br g 3 3 τ y = pd (fun z => g z 3 τ) 3 y - 1 / 2 * pd (fun z => g z 3 3) τ y := by
  simp only [Einstein1915.Nov4.br]; ring

theorem eq67 : Eq67 := by
  refine ⟨br33, fun h y w τ hτ h0 => ⟨?_, ?_⟩, fun h y w => ?_⟩
  · refine ((eqBr817 h y w).1 τ hτ).congr_deriv ?_
    rw [br33, h0]; ring
  · refine hasDerivAt_of_eq_mul (F := fun _ => -(1 / 2) * pd (fun z => h z 3 3) τ y) (fun ε => ?_)
      continuousAt_const
    rw [pd_gfam_apply]; ring
  · refine (eqBr817 h y w).2.congr_deriv ?_
    rw [br33]; ring

theorem eqOnlyG44 : EqOnlyG44 := by
  refine ⟨fun h h' y w τ hτ he h0 h0' => ⟨-(1 / 2) * pd (fun z => h z 3 3) τ y, (eq67.2.1 h y w τ hτ h0).1, ?_⟩,
    fun z => by simp [hT], ?_, ?_⟩
  · have := (eq67.2.1 h' y w τ hτ h0').1
    rwa [← pd_eq_of_eventuallyEq he τ] at this
  · refine ((eqBr817 hT 0 ![0, 0, 0]).1 0 (by decide)).congr_deriv ?_
    have e1 : (fun z => hT z 3 0) = fun z : Pt => z 3 := by funext z; simp [hT]
    have e2 : (fun z => hT z 3 3) = fun _ : Pt => (0 : ℝ) := by funext z; simp [hT]
    rw [br33, e1, e2, pd_coord', pd_const]; norm_num
  · refine ((eqBr817 (fun _ => 0) 0 ![0, 0, 0]).1 0 (by decide)).congr_deriv ?_
    have e0 : ∀ a b : Fin 4, (fun z : Pt => ((fun _ : Pt => (0 : Matrix (Fin 4) (Fin 4) ℝ)) z) a b)
        = fun _ : Pt => (0 : ℝ) := fun a b => funext fun z => rfl
    rw [br33, e0, e0, pd_const, pd_const]; norm_num

/-! ## p. 816 -/

theorem quad_flat (y u : Pt) : quad (flatMetric y) u = -u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 + u 3 ^ 2 := by
  simp [quad, flat_apply, Fin.sum_univ_four]; ring

theorem slowU_one (w : Fin 3 → ℝ) :
    slowU w 1 = ![w 0, w 1, w 2, Real.sqrt (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))] := by
  simp [slowU, u4]

theorem eqComp816 : EqComp816 := by
  intro y
  refine ⟨fun w => ?_, fun V hV => ?_⟩
  · have hS0 : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by positivity
    have hsq : Real.sqrt (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2 = 1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) :=
      Real.sq_sqrt (by linarith)
    have hpos : 0 < Real.sqrt (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) := Real.sqrt_pos.2 (by linarith)
    refine ⟨?_, ?_, fun u h0 h1 h2 h3 hq => ?_, ?_⟩
    · rw [quad_flat, slowU_one]; simp; linarith
    · rw [slowU_one]; simpa using hpos
    · rw [quad_flat, h0, h1, h2] at hq
      have h3' : u 3 = Real.sqrt (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) := by
        rw [← Real.sqrt_sq h3.le]; arith_congr; linarith
      rw [slowU_one]; funext i; fin_cases i <;> simp [h0, h1, h2, h3']
    · unfold vSpeed
      rw [slowU_one]; simp only [Matrix.cons_val]
      simp only [div_pow, hsq, ← add_div]
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
      linarith
  · set D := 1 - (V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2) with hD
    have hD0 : 0 < D := by rw [hD]; linarith
    set r := Real.sqrt D with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hD0
    have hr2 : r ^ 2 = D := Real.sq_sqrt hD0.le
    have key : ∀ w : Fin 3 → ℝ, (∀ i : Fin 3, slowU w 1 i.castSucc / slowU w 1 3 = V i) ↔ ∀ i, w i = V i / r := by
      intro w
      have hsq : Real.sqrt (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2 = 1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) :=
        Real.sq_sqrt (by positivity)
      have hpos : 0 < Real.sqrt (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) := Real.sqrt_pos.2 (by positivity)
      set u := Real.sqrt (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) with hu
      have hcomp : (∀ i : Fin 3, slowU w 1 i.castSucc / slowU w 1 3 = V i) ↔ ∀ i, w i = V i * u := by
        rw [slowU_one]
        refine forall_congr' fun i => ?_
        fin_cases i <;> simp [← hu, div_eq_iff hpos.ne']
      rw [hcomp]
      constructor
      · intro hw
        have hu2 : u ^ 2 * D = 1 := by
          have := hsq; rw [hw 0, hw 1, hw 2] at this; rw [hD]; nlinarith
        have hur : u * r = 1 := by
          have h1 : (u * r) ^ 2 = 1 := by rw [mul_pow, hr2]; exact hu2
          have h2 : 0 < u * r := mul_pos hpos hr0
          nlinarith
        intro i; rw [hw i, eq_div_iff hr0.ne', mul_assoc, hur, mul_one]
      · intro hw
        have hS : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = (V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2) / D := by
          rw [hw 0, hw 1, hw 2, div_pow, div_pow, div_pow, hr2]; ring
        have hu' : u = 1 / r := by
          rw [hu, hS]
          have : 1 + (V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2) / D = (1 / r) ^ 2 := by
            rw [div_pow, hr2]; field_simp; rw [hD]; ring
          rw [this, Real.sqrt_sq (by positivity)]
        intro i; rw [hw i, hu']; field_simp
    refine ⟨fun i => V i / r, (key _).2 fun i => rfl, fun w hw => funext fun i => (key w).1 hw i⟩

theorem eqVPrinted816 : EqVPrinted816 := by
  refine ⟨fun dx l hl => ?_, fun dx l hl => ?_, ?_, ?_⟩
  · unfold vSpeed
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hl]
  · unfold vPrinted
    simp only [Pi.smul_apply, smul_eq_mul]
    have e : ∀ a b : ℝ, (l * a) ^ 2 / (l * b) = l * (a ^ 2 / b) := fun a b => by
      rw [show (l * a) ^ 2 = l * (l * a ^ 2) by ring, mul_div_assoc, mul_div_mul_left _ _ hl.ne']
    rw [e, e, e, ← mul_add, ← mul_add, Real.sqrt_mul hl.le]
  · simp [vPrinted]
  · simp [vSpeed]

theorem eqSecond816 : EqSecond816 := by
  intro w
  refine ⟨u4_zero w, ?_, fun ε => ⟨?_, ?_⟩, fun i => ?_⟩
  · have hf : HasDerivAt (fun ε : ℝ => 1 + ε ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))
        (↑2 * (0 : ℝ) ^ (2 - 1) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _).const_add 1
    have := hf.sqrt (by simp)
    unfold u4
    convert this using 1; simp
  · unfold u4
    rw [Real.le_sqrt' one_pos, one_pow]
    have : 0 ≤ ε ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by positivity
    linarith
  · unfold u4
    have ht : 0 ≤ ε ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by positivity
    have : Real.sqrt (1 + ε ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))
        ≤ 1 + ε ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / 2 := by
      rw [Real.sqrt_le_iff]; constructor
      · linarith
      · nlinarith
    linarith
  · fin_cases i <;> simpa [slowU] using hasDerivAt_mul_const _

/-! ## T_44 = ϱ = T -/

/-- T^α_σ along the family, divided by ε. -/
noncomputable def TF (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (w : Pt → Fin 3 → ℝ) (α σ : Fin 4) (y : Pt)
    (ε : ℝ) : ℝ :=
  -(if α = σ then 1 else 0) * (ε * p y) + ulow (gfam h ε) (slowField w ε) σ y * slowU (w y) ε α * ρ y

theorem Tfam_eq (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (w : Pt → Fin 3 → ℝ) (ε : ℝ) (α σ : Fin 4)
    (y : Pt) : Tfam h p ρ w ε α σ y = ε * TF h p ρ w α σ y ε := by
  simp only [Tfam, Tfl, TF, slowField]; ring

theorem cont_ulow (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (w : Pt → Fin 3 → ℝ) (σ : Fin 4) (y : Pt) :
    Continuous (fun ε => ulow (gfam h ε) (slowField w ε) σ y) := by
  unfold ulow slowField
  exact continuous_finsetSum _ fun β _ => (cont_gfam h y σ β).mul (cont_slowU (w y) β)

theorem cont_TF (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (w : Pt → Fin 3 → ℝ) (α σ : Fin 4) (y : Pt) :
    Continuous (TF h p ρ w α σ y) := by
  unfold TF
  exact (continuous_const.mul (continuous_id.mul continuous_const)).add
    (((cont_ulow h w σ y).mul (cont_slowU (w y) α)).mul continuous_const)

theorem TF_zero (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (w : Pt → Fin 3 → ℝ) (α σ : Fin 4) (y : Pt) :
    TF h p ρ w α σ y 0 = Tdust ρ α σ y := by
  simp only [TF, ulow, slowField, gfam_zero, slowU_zero, flat_apply, Fin.sum_univ_four, Tdust]
  fin_cases α <;> fin_cases σ <;> simp

theorem eqT817 : EqT817 := by
  intro h p ρ w y
  refine ⟨fun α σ => ?_, fun σ τ => ?_, ?_⟩
  · have := hasDerivAt_of_eq_mul (fun ε => Tfam_eq h p ρ w ε α σ y) (cont_TF h p ρ w α σ y).continuousAt
    rwa [TF_zero] at this
  · have e : ∀ ε, Tlow (gfam h ε) (Tfam h p ρ w ε) σ τ y = ε * ∑ α, gfam h ε y α τ * TF h p ρ w α σ y ε := by
      intro ε; simp only [Tlow, Tfam_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    have hc : ContinuousAt (fun ε => ∑ α, gfam h ε y α τ * TF h p ρ w α σ y ε) 0 :=
      contAt_sum _ fun α => ((cont_gfam h y α τ).mul (cont_TF h p ρ w α σ y)).continuousAt
    have := hasDerivAt_of_eq_mul e hc
    convert this using 1
    simp only [gfam_zero, TF_zero, flat_apply, Tdust, Fin.sum_univ_four]
    fin_cases σ <;> fin_cases τ <;> simp
  · have e : ∀ ε, laue (Tfam h p ρ w ε) y = ε * ∑ μ, TF h p ρ w μ μ y ε := by
      intro ε; simp only [laue, Tfam_eq, Finset.mul_sum]
    have hc : ContinuousAt (fun ε => ∑ μ, TF h p ρ w μ μ y ε) 0 :=
      contAt_sum _ fun μ => (cont_TF h p ρ w μ μ y).continuousAt
    have := hasDerivAt_of_eq_mul e hc
    convert this using 1
    simp [TF_zero, Tdust]

/-! ## p. 818: the left side of (53) along the family -/

theorem row47_gfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) (ε : ℝ) :
    row47 (gfam h ε) y μ ν = ε * (∑ α, pd (fun z => GF h μ ν α z ε) α y
      + ε * ∑ α, ∑ β, GF h μ β α y ε * GF h ν α β y ε) := by
  unfold row47
  simp only [Gam45_gfam]
  rw [mul_add, Finset.mul_sum]
  arith_congr
  · exact Finset.sum_congr rfl fun α _ => pd_cmul ε _ α y
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

/-- ∂/∂x_α of −Σ_β g^{αβ}(ε) [μν, β] of h at y is continuous in ε at 0, for h C² at y. -/
theorem contAt_pdGF (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => h z a b) y)
    (μ ν α : Fin 4) : ContinuousAt (fun ε => pd (fun z => GF h μ ν α z ε) α y) 0 := by
  have hF : ∀ i j, ContDiffAt ℝ 1 (fun q : ℝ × Pt => gfam h q.1 q.2 i j) (0, y) := fun i j => by
    simp only [gfam_apply]
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × Pt => h q.2 i j) (0, y) :=
      ((hC i j).of_le (by norm_num)).comp (0, y) contDiffAt_snd
    exact contDiffAt_const.add (contDiffAt_fst.mul h1)
  have hd : (gfam h (0, y).1 (0, y).2).det ≠ 0 := by
    show (gfam h 0 y).det ≠ 0
    rw [gfam_zero]; exact det_flat y
  have hb : ∀ β, ContDiffAt ℝ 1 (fun q : ℝ × Pt => br h μ ν β q.2) (0, y) := fun β =>
    ContDiffAt.comp (g := br h μ ν β) (f := Prod.snd) (0, y) (contDiffAt_br1 hC μ ν β) contDiffAt_snd
  have hU : ContDiffAt ℝ 1 (Function.uncurry fun (ε : ℝ) (z : Pt) => GF h μ ν α z ε) (0, y) := by
    show ContDiffAt ℝ 1 (fun q : ℝ × Pt => -∑ β, gup (gfam h q.1 q.2) α β * br h μ ν β q.2) (0, y)
    refine (ContDiffAt.sum fun β _ => ?_).neg
    simp only [gup_apply]
    exact (contDiffAt_inv4 (F := fun q : ℝ × Pt => gfam h q.1 q.2) hF hd β α).mul (hb β)
  have hD : ContDiffAt ℝ 0 (fun ε => fderiv ℝ (fun z => GF h μ ν α z ε) ((fun _ : ℝ => y) ε)) 0 :=
    hU.fderiv contDiffAt_const (by norm_num)
  exact hD.continuousAt.clm_apply continuousAt_const

theorem contAt_GFGF (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) :
    ContinuousAt (fun ε : ℝ => ε * ∑ α, ∑ β, GF h μ β α y ε * GF h ν α β y ε) 0 := by
  have h1 : ∀ α β, ContinuousAt (fun ε : ℝ => GF h μ β α y ε * GF h ν α β y ε) 0 := fun α β =>
    (contAt_GF h μ β α y).fun_mul (contAt_GF h ν α β y)
  have h2 : ContinuousAt (fun ε : ℝ => ∑ α, ∑ β, GF h μ β α y ε * GF h ν α β y ε) 0 :=
    contAt_sum _ fun α => contAt_sum _ fun β => h1 α β
  have h3 : ContinuousAt (fun ε : ℝ => ε) 0 := continuousAt_id
  exact h3.fun_mul h2

theorem hasDerivAt_row47 (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt)
    (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => h z a b) y)
    (μ ν : Fin 4) :
    HasDerivAt (fun ε => row47 (gfam h ε) y μ ν) (∑ α, pd (fun z => GF h μ ν α z 0) α y) 0 := by
  have hc : ContinuousAt (fun ε => ∑ α, pd (fun z => GF h μ ν α z ε) α y
      + ε * ∑ α, ∑ β, GF h μ β α y ε * GF h ν α β y ε) 0 := by
    have h1 : ContinuousAt (fun ε => ∑ α, pd (fun z => GF h μ ν α z ε) α y) 0 :=
      contAt_sum _ fun α => contAt_pdGF h y hC μ ν α
    exact h1.fun_add (contAt_GFGF h y μ ν)
  have := hasDerivAt_of_eq_mul (fun ε => row47_gfam h y μ ν ε) hc
  simpa using this

theorem GF_fun_zero (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν α : Fin 4) :
    (fun z => GF h μ ν α z 0) = fun z => if α = 3 then -br h μ ν α z else br h μ ν α z :=
  funext fun z => GF_flat_val h μ ν α z

theorem eqBr818 : EqBr818 := by
  intro h y hC μ ν
  refine ⟨?_, ?_⟩
  · have := hasDerivAt_row47 h y hC μ ν
    convert this using 1
    simp only [GF_fun_zero, Fin.sum_univ_four]
    simp only [Fin.reduceEq, ↓reduceIte, pd_neg_fun]
    ring
  · have e : ∀ ε, (∑ α, ∑ β, Gam45 (gfam h ε) μ β α y * Gam45 (gfam h ε) ν α β y)
        = ε * (ε * ∑ α, ∑ β, GF h μ β α y ε * GF h ν α β y ε) := by
      intro ε; simp only [Gam45_gfam, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have := hasDerivAt_of_eq_mul e (contAt_GFGF h y μ ν)
    simpa using this

/-- For h static, [44, α] of h is −½ ∂h_44/∂x_α. -/
theorem br33_static (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ (a b : Fin 4) (z : Pt), pd (fun z => h z a b) 3 z = 0)
    (α : Fin 4) : (fun z => br h 3 3 α z) = fun z => -(1 / 2) * pd (fun z => h z 3 3) α z := by
  funext z; rw [br33, hs]; ring

theorem lap3_gfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (y : Pt) :
    lap3 (fun z => gfam h ε z 3 3) y = ε * lap3 (fun z => h z 3 3) y := by
  simp only [lap3, pd2, pd_gfam, pd_cmul]; ring

theorem eqDelta818 : EqDelta818 := by
  intro h y hC hs
  refine ⟨?_, ?_⟩
  · have := (eqBr818 h y hC 3 3).1
    convert this using 1
    simp only [br33_static h hs, pd_cmul]
    have h3 : pd (fun z => h z 3 3) 3 = fun _ => 0 := funext fun z => hs 3 3 z
    rw [h3, pd_const]
    simp only [lap3, pd2]; ring
  · refine hasDerivAt_of_eq_mul (F := fun _ => -(1 / 2) * lap3 (fun z => h z 3 3) y) (fun ε => ?_)
      continuousAt_const
    rw [lap3_gfam]; ring

theorem hasDerivAt_rhs53 (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (w : Pt → Fin 3 → ℝ) (κ : ℝ)
    (y : Pt) : HasDerivAt (fun ε => rhs53 (gfam h ε) κ (Tfam h p ρ w ε) 3 3 y) (-κ * (ρ y - 1 / 2 * ρ y)) 0 := by
  obtain ⟨-, hT, hL⟩ := eqT817 h p ρ w y
  have hg : HasDerivAt (fun ε => gfam h ε y 3 3) (h y 3 3) 0 := by
    simp only [gfam_apply]; exact (hasDerivAt_mul_const _).const_add _
  have hL0 : laue (Tfam h p ρ w 0) y = 0 := by simp [laue, Tfam_eq]
  have hP := hg.mul hL
  rw [hL0, gfam_zero] at hP
  have e : (fun ε => rhs53 (gfam h ε) κ (Tfam h p ρ w ε) 3 3 y)
      = fun ε => -κ * (Tlow (gfam h ε) (Tfam h p ρ w ε) 3 3 y
          - 1 / 2 * (gfam h ε y 3 3 * laue (Tfam h p ρ w ε) y)) := by
    funext ε; simp only [rhs53]; ring
  rw [e]
  refine ((hT 3 3).sub (hP.const_mul (1 / 2))).const_mul (-κ) |>.congr_deriv ?_
  simp [Tdust, flat_apply]

theorem eq68 : Eq68 := by
  intro h p ρ w κ y hC hs
  have hrow := (eqDelta818 h y hC hs).1
  have hrhs := hasDerivAt_rhs53 h p ρ w κ y
  constructor
  · rintro ⟨D, h1, h2⟩
    have e1 := hrow.unique h1
    have e2 := hrhs.unique h2
    linarith
  · intro hl
    refine ⟨_, hrow, hrhs.congr_deriv ?_⟩
    rw [hl]; ring

/-! ## (68a) -/

theorem pd2_congr {f f' : Pt → ℝ} {x : Pt} (hf : f =ᶠ[𝓝 x] f') (a b : Fin 4) : pd2 f a b x = pd2 f' a b x := by
  have hpd : pd f a =ᶠ[𝓝 x] pd f' a :=
    hf.eventuallyEq_nhds.mono fun z hz => pd_eq_of_eventuallyEq hz a
  exact pd_eq_of_eventuallyEq hpd b

theorem lap3_congr {f f' : Pt → ℝ} {x : Pt} (hf : f =ᶠ[𝓝 x] f') : lap3 f x = lap3 f' x := by
  simp only [lap3, pd2_congr hf]

theorem pd_sq_coord (i c : Fin 4) (x : Pt) : pd (fun z : Pt => z i ^ 2) c x = if i = c then 2 * x i else 0 := by
  rw [Einstein1915.Nov18.pd_pow_fun (by fun_prop) 2 c, pd_coord']
  split_ifs <;> simp

theorem pd_q (c : Fin 4) :
    pd (fun z : Pt => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) c = fun x => if c = 3 then 0 else 2 * x c := by
  funext x
  rw [pd_add (by fun_prop) (by fun_prop), pd_add (by fun_prop) (by fun_prop), pd_sq_coord, pd_sq_coord, pd_sq_coord]
  fin_cases c <;> simp

theorem pd2_q (c : Fin 4) (hc : c ≠ 3) (x : Pt) : pd2 (fun z : Pt => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) c c x = 2 := by
  show pd (pd (fun z : Pt => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) c) c x = 2
  rw [pd_q]; simp only [hc, ↓reduceIte]
  rw [pd_cmul, pd_coord']; simp

theorem pd2_affine (A B : ℝ) (g : Pt → ℝ) (a b : Fin 4) (x : Pt) :
    pd2 (fun z => A + B * g z) a b x = B * pd2 g a b x := by
  have e : pd (fun z => A + B * g z) a = fun z => B * pd g a z := by
    funext z; simp only [pd, fderiv_const_add]; exact pd_cmul B g a z
  show pd (pd (fun z => A + B * g z) a) b x = B * pd (pd g a) b x
  rw [e, pd_cmul]

theorem lap3_inside (C ρ₀ R : ℝ) (x : Pt) (hx : rr x < R) : lap3 (ballPot C ρ₀ R) x = 4 * Real.pi * C * ρ₀ := by
  have hev : ballPot C ρ₀ R =ᶠ[𝓝 x] fun z => -C * (2 * Real.pi * ρ₀ * R ^ 2)
      + C * (2 * Real.pi * ρ₀) / 3 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
    have hopen : IsOpen {z : Pt | rr z < R} := isOpen_lt continuous_rr continuous_const
    filter_upwards [hopen.mem_nhds hx] with z hz
    simp only [ballPot, le_of_lt hz, ↓reduceIte, rr_sq]; ring
  rw [lap3_congr hev]
  simp only [lap3, pd2_affine, pd2_q 0 (by decide), pd2_q 1 (by decide), pd2_q 2 (by decide)]
  ring

theorem lap3_inv_rr (k : ℝ) (x : Pt) (hx : rr x ≠ 0) : lap3 (fun z => k / rr z) x = 0 := by
  have hne : ∀ᶠ z in 𝓝 x, rr z ≠ 0 := (continuous_rr.continuousAt).eventually_ne hx
  let F : ℝ → ℝ := fun r => -(k / r ^ 3)
  have hG : ∀ r : ℝ, r ≠ 0 → HasDerivAt (fun r : ℝ => k / r) (-(k / r ^ 2)) r := fun r hr => by
    have := (hasDerivAt_inv hr).const_mul k
    convert this using 1
    · funext t; simp [div_eq_mul_inv]
    · ring
  have hpd : ∀ σ : Fin 4, pd (fun z => k / rr z) σ =ᶠ[𝓝 x] fun z => xs z σ * F (rr z) := fun σ => by
    filter_upwards [hne] with z hz
    rw [pd_radial (fun r => k / r) z hz (hG _ hz).differentiableAt σ, (hG _ hz).deriv]
    simp only [F]; field_simp
  have hF : HasDerivAt F (3 * k / rr x ^ 4) (rr x) := by
    have := (hasDerivAt_pow 3 (rr x)).inv (pow_ne_zero 3 hx) |>.const_mul (-k)
    convert this using 1
    · funext t; simp [F, div_eq_mul_inv]
    · field_simp; ring
  have hsum := radial_div F x hx hF.differentiableAt
  rw [hF.deriv] at hsum
  have h3 : pd (fun y => xs y 3 * F (rr y)) 3 x = 0 := by
    have : (fun y => xs y 3 * F (rr y)) = fun _ => 0 := funext fun y => by simp [xs]
    rw [this, pd_const]
  simp only [Fin.sum_univ_four, h3, add_zero] at hsum
  have e : ∀ σ : Fin 4, pd2 (fun z => k / rr z) σ σ x = pd (fun y => xs y σ * F (rr y)) σ x := fun σ =>
    pd_eq_of_eventuallyEq (hpd σ) σ
  simp only [lap3, e, hsum]
  simp only [F]
  field_simp
  ring

theorem eq68a : Eq68a := by
  refine ⟨fun h ρ κ y hl => ?_, fun C ρ₀ R κ x hρ hx => ?_, fun C ρ₀ R x hR hx => ?_, fun C ρ₀ R x hx => ?_⟩
  · have e : (fun z => h z 3 3 / 2) = fun z => 1 / 2 * h z 3 3 := funext fun z => by ring
    rw [e]
    simp only [lap3, pd2_cmul] at hl ⊢
    linear_combination (1 / 2 : ℝ) * hl
  · rw [lap3_inside C ρ₀ R x hx]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    constructor
    · intro h
      field_simp
      have := mul_right_cancel₀ hρ (show (8 * Real.pi * C) * ρ₀ = κ * ρ₀ by linarith)
      linarith
    · intro h; rw [h]; field_simp; ring
  · have hr : rr x ≠ 0 := by linarith
    have hev : ballPot C ρ₀ R =ᶠ[𝓝 x] fun z => (-C * (4 * Real.pi / 3 * ρ₀ * R ^ 3)) / rr z := by
      have hopen : IsOpen {z : Pt | R < rr z} := isOpen_lt continuous_const continuous_rr
      filter_upwards [hopen.mem_nhds hx] with z hz
      simp only [ballPot, not_le.2 hz, ↓reduceIte]; ring
    rw [lap3_congr hev, lap3_inv_rr _ x hr]
  · rw [hx]
    by_cases hR : R = 0
    · subst hR; simp
    · field_simp; ring

/-! ## (69) and the Poisson equation of p. 807 -/

theorem eq69 : Eq69 := by
  refine ⟨fun κ K c hc => ⟨fun hI => ?_, fun hk I => ?_⟩, fun c hc1 hc2 => ?_⟩
  · have h1 := hI 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at h1
    field_simp
    linarith
  · rw [hk]; field_simp
  · have hc0 : 0 < c := by linarith
    have hsq : 0 < c ^ 2 := by positivity
    have hlo : (2997 * 10 ^ 7 : ℝ) ^ 2 ≤ c ^ 2 := by nlinarith
    have hhi : c ^ 2 ≤ (3 * 10 ^ 10 : ℝ) ^ 2 := by nlinarith
    have p1 := Real.pi_gt_d6
    have p2 := Real.pi_lt_d6
    constructor
    · rw [le_div_iff₀ hsq]; nlinarith
    · rw [div_lt_iff₀ hsq]; nlinarith

theorem eqPoisson807 : EqPoisson807 := by
  intro κ K c hK hc hk
  subst hk
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hpi := Real.pi_gt_three
  have hX : 4 * Real.pi * K ≠ 0 := mul_ne_zero (by positivity) hK
  constructor
  · rw [show 4 * Real.pi * (8 * Real.pi * K / c ^ 2) = 4 * Real.pi * K * (8 * Real.pi / c ^ 2) by ring,
      mul_eq_left₀ hX, div_eq_one_iff_eq hc2, eq_comm]
  · intro h
    have hY : 4 * Real.pi * (K / c ^ 2) ≠ 0 := mul_ne_zero (by positivity) (div_ne_zero hK hc2)
    rw [show 4 * Real.pi * (8 * Real.pi * K / c ^ 2) = 4 * Real.pi * (K / c ^ 2) * (8 * Real.pi) by ring,
      mul_eq_left₀ hY] at h
    linarith

/-! ## Further lemmas -/

/-- A field: h_44 = x₄, every other component 0. -/
noncomputable def h44tr : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if a = 3 ∧ b = 3 then z 3 else 0

/-- On the reading of "wobei ds = dx₄ = dt gesetzt ist" for τ = 4: with x₄ = t, d²x₄/dt² is 0 identically, but for h_44
= x₄ at the origin, with w = 0, the right side of (46) for τ = 4 has the first-order part −½, not 0. The two differ in
first order; for τ = 1, 2, 3 they agree in first order. -/
theorem eq67_temporal_not_dt :
    HasDerivAt (fun ε => rhs46 (gfam h44tr ε) 0 (slowU ![0, 0, 0] ε) 3) (-(1 / 2)) 0
    ∧ ¬ HasDerivAt (fun ε => rhs46 (gfam h44tr ε) 0 (slowU ![0, 0, 0] ε) 3) 0 0 := by
  have e : (fun z => h44tr z 3 3) = fun z : Pt => z 3 := by funext z; simp [h44tr]
  have h1 : HasDerivAt (fun ε => rhs46 (gfam h44tr ε) 0 (slowU ![0, 0, 0] ε) 3) (-(1 / 2)) 0 := by
    refine (eq67.2.2 h44tr 0 ![0, 0, 0]).congr_deriv ?_
    rw [e, pd_coord']; norm_num
  refine ⟨h1, fun h0 => ?_⟩
  have := h1.unique h0
  norm_num at this

theorem quad_gfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (y u : Pt) :
    quad (gfam h ε y) u = quad (flatMetric y) u + ε * quad (h y) u := by
  simp only [quad, gfam_apply, Fin.sum_univ_four]; ring

theorem quad_flat_slowU (y : Pt) (w : Fin 3 → ℝ) (ε : ℝ) : quad (flatMetric y) (slowU w ε) = 1 := by
  rw [quad_flat]
  have h0 : 0 ≤ 1 + ε ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by positivity
  simp only [slowU, u4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [Real.sq_sqrt h0]; ring

/-- `slowU w ε` is normalized in the field (4), not in the field (4) + ε h. Exactly, g_{μν} u_μ u_ν = 1 + ε h_{μν} u_μ
u_ν along the family, whose first-order part is h_44 at the point. -/
theorem quad_slowU_gfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (w : Fin 3 → ℝ) :
    (∀ ε, quad (gfam h ε y) (slowU w ε) = 1 + ε * quad (h y) (slowU w ε))
    ∧ HasDerivAt (fun ε => quad (gfam h ε y) (slowU w ε)) (h y 3 3) 0 := by
  have hq : ∀ ε, quad (gfam h ε y) (slowU w ε) = 1 + ε * quad (h y) (slowU w ε) := fun ε => by
    rw [quad_gfam, quad_flat_slowU]
  refine ⟨hq, ?_⟩
  have hc : ContinuousAt (fun ε => quad (h y) (slowU w ε)) 0 := by
    simp only [quad]
    exact contAt_sum _ fun σ => contAt_sum _ fun τ =>
      (continuousAt_const.mul (cont_slowU w σ).continuousAt).mul (cont_slowU w τ).continuousAt
  have hd := (hasDerivAt_mul_self hc).const_add 1
  have e : (fun ε => quad (gfam h ε y) (slowU w ε)) = fun ε => 1 + ε * quad (h y) (slowU w ε) := funext hq
  rw [e]
  refine hd.congr_deriv ?_
  simp [quad, slowU_zero]

/-- A field: h_14 = h_41 = x₁ x₄, every other component 0. -/
noncomputable def hSr : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then z 0 * z 3 else 0

theorem pd_x0x3 (x : Pt) : pd (fun z : Pt => z 0 * z 3) 3 x = x 0 := by
  rw [pd_mul (x := x) (by fun_prop) (by fun_prop), pd_coord', pd_coord']; simp

theorem pd_x0 (c : Fin 4) (x : Pt) : pd (fun z : Pt => z 0) c x = if c = 0 then 1 else 0 := by
  rw [pd_coord']; by_cases hc : c = 0 <;> simp [hc, eq_comm]

/-- On the Δ row: ∂h_{μν}/∂x₄ = 0 at the point alone does not give `EqDelta818`, whose hypothesis is ∂h_{μν}/∂x₄ = 0
everywhere. For h_14 = h_41 = x₁ x₄ at the origin, every ∂h_{μν}/∂x₄ vanishes there and h_44 = 0, but the left side of
(53) at 44 has the first-order part 1 ([44, 1] = x₁), not −½ Δh_44 = 0. -/
theorem eqDelta818_needs_static_near :
    (∀ a b, ContDiffAt ℝ 2 (fun z => hSr z a b) 0) ∧ (∀ a b, pd (fun z => hSr z a b) 3 0 = 0)
    ∧ (∀ z, hSr z 3 3 = 0) ∧ HasDerivAt (fun ε => row47 (gfam hSr ε) 0 3 3) 1 0
    ∧ ¬ ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => h z a b) y) →
        (∀ a b, pd (fun z => h z a b) 3 y = 0) →
        HasDerivAt (fun ε => row47 (gfam h ε) y 3 3) (-(1 / 2) * lap3 (fun z => h z 3 3) y) 0 := by
  have hC : ∀ a b, ContDiffAt ℝ 2 (fun z => hSr z a b) 0 := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [hSr] <;> fun_prop
  have hs : ∀ a b, pd (fun z => hSr z a b) 3 0 = 0 := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [hSr, pd_x0x3, pd_const]
  have h33 : (fun z => hSr z 3 3) = fun _ : Pt => (0 : ℝ) := funext fun z => by simp [hSr]
  have hb0 : (fun z => br hSr 3 3 0 z) = fun z : Pt => z 0 := funext fun z => by
    rw [br33]
    have e30 : (fun z => hSr z 3 0) = fun z : Pt => z 0 * z 3 := funext fun z => by simp [hSr]
    rw [e30, h33, pd_x0x3, pd_const]; ring
  have hbi : ∀ α : Fin 4, α ≠ 0 → (fun z => br hSr 3 3 α z) = fun _ : Pt => (0 : ℝ) := fun α hα =>
    funext fun z => by
      rw [br33, h33, pd_const]
      have e3α : (fun z => hSr z 3 α) = fun _ : Pt => (0 : ℝ) := funext fun z => by simp [hSr, hα]
      rw [e3α, pd_const]; ring
  have hrow : HasDerivAt (fun ε => row47 (gfam hSr ε) 0 3 3) 1 0 := by
    refine ((eqBr818 hSr 0 hC 3 3).1).congr_deriv ?_
    rw [hb0, hbi 1 (by decide), hbi 2 (by decide), hbi 3 (by decide), pd_x0, pd_const, pd_const, pd_const]
    norm_num
  refine ⟨hC, hs, fun z => by simp [hSr], hrow, fun H => ?_⟩
  have h2 := H hSr 0 hC hs
  rw [h33] at h2
  have hz : ∀ c, pd (fun _ : Pt => (0 : ℝ)) c = fun _ => 0 := fun c => funext fun z => pd_const 0 c
  have := hrow.unique h2
  simp only [lap3, pd2, hz, pd_const] at this
  norm_num at this

theorem diffAt_GF (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) (y : Pt) :
    DifferentiableAt ℝ (GF h μ ν τ y) 0 := by
  have hF : ∀ i j, ContDiffAt ℝ 1 (fun ε : ℝ => gfam h ε y i j) 0 := fun i j => by
    simp only [gfam_apply]; fun_prop
  have hd : (gfam h 0 y).det ≠ 0 := by rw [gfam_zero]; exact det_flat y
  have hg : ∀ α, DifferentiableAt ℝ (fun ε => gup (gfam h ε y) τ α) 0 := fun α => by
    simp only [gup_apply]
    exact (contDiffAt_inv4 hF hd α τ).differentiableAt one_ne_zero
  unfold GF
  simp only [Fin.sum_univ_four]
  exact ((((hg 0).mul_const _).add ((hg 1).mul_const _)).add ((hg 2).mul_const _)).add ((hg 3).mul_const _) |>.neg

/-- On "daß … die Größen Γ^τ_{μν} alle kleine Größen mindestens erster Ordnung sind" and its derivative reading: along
the family every Γ^τ_{μν} is O(ε) at every point, for every h, and Γ^τ_{μν} minus its first-order term ε GF(0) is O(ε²),
not only o(ε). -/
theorem Gam45_gfam_isBigO (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) (y : Pt) :
    (fun ε => Gam45 (gfam h ε) μ ν τ y) =O[𝓝 0] (fun ε => ε)
    ∧ (fun ε => Gam45 (gfam h ε) μ ν τ y - ε * GF h μ ν τ y 0) =O[𝓝 0] (fun ε => ε ^ 2) := by
  have hb : GF h μ ν τ y =O[𝓝 0] (fun _ => (1 : ℝ)) := (contAt_GF h μ ν τ y).tendsto.isBigO_one ℝ
  refine ⟨((isBigO_refl (fun ε : ℝ => ε) (𝓝 0)).mul hb).congr (fun ε => ?_) (fun ε => mul_one ε), ?_⟩
  · rw [Gam45_gfam]
  · have hs := (isBigO_refl (fun ε : ℝ => ε) (𝓝 0)).mul (diffAt_GF h μ ν τ y).isBigO_sub
    refine hs.congr (fun ε => ?_) (fun ε => ?_)
    · rw [Gam45_gfam]; ring
    · simp only [sub_zero]; ring

/-- A field: h_44 = 1, every other component 0. -/
noncomputable def h44oner : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun _ => Matrix.diagonal ![0, 0, 0, 1]

/-- On the second row of (53), √−g = 1: the family need not satisfy it. For h_44 = 1, g = (4) + ε h has the determinant
−(1 + ε) at every point, and √−g (leg 27's `sqrtg`) has the first-order part ½, not 0. `Eq68` is a statement about the
44 component of the first row of (53) alone. -/
theorem sqrtg_gfam_h44oner :
    (∀ (ε : ℝ) (y : Pt), (gfam h44oner ε y).det = -(1 + ε))
    ∧ ∀ y : Pt, HasDerivAt (fun ε => sqrtg (gfam h44oner ε) y) (1 / 2) 0 := by
  have hdet : ∀ (ε : ℝ) (y : Pt), (gfam h44oner ε y).det = -(1 + ε) := fun ε y => by
    have e : gfam h44oner ε y = Matrix.diagonal ![-1, -1, -1, 1 + ε] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [gfam_apply, flat_apply, h44oner]
    rw [e, Matrix.det_diagonal, Fin.prod_univ_four]
    simp
  refine ⟨hdet, fun y => ?_⟩
  have e : (fun ε => sqrtg (gfam h44oner ε) y) = fun ε => Real.sqrt (1 + ε) := funext fun ε => by
    simp only [sqrtg, hdet, neg_neg]
  rw [e]
  have hf : HasDerivAt (fun ε : ℝ => 1 + ε) 1 0 := (hasDerivAt_id 0).const_add 1
  have := hf.sqrt (by norm_num)
  refine this.congr_deriv ?_
  norm_num

end Einstein1916.Grundlage
