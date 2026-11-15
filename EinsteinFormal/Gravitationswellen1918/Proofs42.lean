import EinsteinFormal.Gravitationswellen1918.Statements42
import EinsteinFormal.Gravitationswellen1918.Proofs41
import EinsteinFormal.Nov1915.Proofs

/-!
# Proofs for *Über Gravitationswellen* (1918), § 4, leg 42

The eleven Props of `Statements42.lean`.

* Points and isolated systems: `pt3 x t` is affine in (x, t) (`pt3_eq`, `hasFDerivAt_pt3`, `hasDerivAt_pt3`) and
  inverse to `sp3` (`sp3_pt3`, `pt3_sp3`). A field that is 0 for |x| > a at every time has its derivative 0 there
  (`eventually_zero_far`, `fderiv_zero_far`, `dtE_zero_far`); its time slices are continuous with compact support,
  hence integrable (`hasCompactSupport_slice`, `continuous_slice`, `integrable_slice`).
* Differentiation under the integral: for Φ and ∂Φ/∂t jointly continuous and 0 outside the ball, d/dt ∫Φ dV =
  ∫∂Φ/∂t dV, by dominated convergence with the bound on the compact set ball × [t − 1, t + 1] (`hasDerivAt_sintG`);
  so d/dx₄ ∫F dV₀ = ∫∂F/∂x₄ dV₀ (`dtE_eq_pdc`, `deriv_vint`, `dx4_vint`).
* Partial integration in space (Laue's step): ∫ w ∂F/∂x_k dV = −∫ ∂w/∂x_k F dV for F C¹ and 0 outside the ball
  (`integral_mul_pdc`, by Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`); with the weights x_j and
  x_j x_k (`coordC_eq`, `fderiv_coordC`, `fderiv_coord2C`) every row Σ_ν ∂T_μν/∂x_ν becomes −Σ_k ∫∂_k w T_μk dV +
  d/dx₄ ∫w T_μ4 dV (`integral_w_divT`); `eqMom_i`, `eqMom_ii`; a constant divergence is 0 outside the ball
  (`divT_far`); `eqMom162`. The energy row with ½x₂x₃ (`eqEn_ij`); d²/dx₄² = −d²/dt² (`deriv_ofReal_comp`,
  `dx4_dx4`); the virial identity ∫T_ij dV₀ = ½ d²/dx₄² ∫x_i x_j T₄₄ dV₀ for all i, j (`virial`); `eqEnergy162`; with
  T₄₄ = −ρ (`vint_T33_rho`, `eq22_ij`) `eq22`.
* Waves in t − x₁: ∂M(t − x₁)/∂x_l = c′_l M′ with c′ = (−1, 0, 0, −i) (`projV`, `cv`, `pdx_tw`), Σ_l c′_l² = 0
  (`sum_cv_sq`); t₄₁/i of (9) and of the earlier t9err for any wave M(t − x₁) (`t9x_mw`, `t9errx_mw`); `eq27_i`,
  `eqEarlier_i`.
* The moments: 𝔍_ij is C³ with 𝔍⃛_ij = ∫x_i x_j ∂³ρ/∂t³ dV₀ (`hasDerivAt_Jm`, `deriv_Jm`, `deriv2_Jm`, `J3_eq`); the
  profiles of (25), (26) differentiate to −ϰ/4πR · 𝔍⃛ (`hasDerivAt_d2Jm`, `hasDerivAt_prof`); `eq25`, `eq27`,
  `eqEarlier_ii`.
* Orthogonal maps of space: x ↦ Qx is a linear isometry for QᵀQ = 1 (`orthE_orthE`, `norm_orthE`, `oE`) and preserves
  Lebesgue measure (`integral_orthE`); the 𝔍 of the turned system are Q𝔍Qᵀ (`turn_pt3`, `Jm_turn`).
* (28): S = ½ tr(A²) − αᵀA²α + ¼ (αᵀAα)² − ¼ (tr A)² + ½ tr A · αᵀAα in matrix form (`S28_mat`, `ext20_mat`),
  unchanged under A ↦ QAQᵀ, α ↦ Qα (`trace_conj`, `conj_mulVec`, `conj_gram`, `S28_conj`, `ext20_conj`); ½|ttA|² is
  an exact polynomial in the invariants and Σα², which is S at Σα² = 1 (`ttA_sq`); five test arrays fix the
  coefficients (`symm_test`, `uniq28`); `eq28`.
* (29): a Householder reflection carries every unit α to (1, 0, 0) (`exists_frame`); turning the system turns its
  third moments (`Lq`, `turn_eq`, `dtE_turn`, `contDiff_turn`, `turn_far`, `J3_turn`); `S28_frame`; `eq29`.
* Means over directions: `dmean` is linear (`dmean_add`, `dmean_sum`, `dmean_mul`, `dmean_neg`, `dmean_sub`), 1 on the
  constant 1 (`vol_ball_pos`, `dmean_const`), unchanged by orthogonal maps (the ball is mapped onto itself:
  `dmean_orthE`, `dmean_via`), and sees Σα² = 1 (`norm_dir`, `dmean_sphere`, `sphere_sum`). The diagonal reflections
  kill odd moments (`Fl`, `dmean_odd`); the coordinate exchanges equalize the axes (`S01`, `S02`, `S12`), and the
  rational rotation by the 3-4-5 angle relates α₁⁴ to α₁²α₂² (`R345`), so the second moments are δ/3 and the fourth
  (δδ + δδ + δδ)/15 (`m2_diag`, `M2`, `m4_base`, `m4_val`, `m22_val`, `dval4`, `dval22`, `dval0`, `M4`); the means
  of the invariants and of S, brk30/5, and of ext20 (`mean_q`, `mean_r`, `mean_q2`, `mean_S28`, `mean_ext20`);
  `eq30`.
* Spherical symmetry: invariance under the rotations by π about two axes and the cyclic exchange (`D1`, `D3`, `Pc`)
  forces a scalar array (`fixed_scalar`), so 𝔍 and 𝔍⃛ are multiples of δ (`Jm_inv`, `sphere_J`, `dtE_inv`); S of a
  scalar array is 0 at unit α (`S28_one`); brk30 is a sum of squares, 0 exactly for scalar arrays (`brk30_eq`,
  `brk30_iff`); `eqSphere164`, `eqEarlier164`.
* The far field: the integrands of (7) and (7a) differ by T(t − r)(1/r − 1/R) + (T(t − r) − T(t − R))/R, bounded by
  M₀a/(R(R − a)) through |r − R| ≤ |x₀| ≤ a and by M₁a/R through the mean value theorem in the time (`far_pt`); both
  integrands are continuous on the ball |x₀| ≤ a, which excludes x, and 0 outside it (`integrable_of_far`); the
  integral of the indicator bound is the volume of the ball times the bound; `eqFar162`.
* Further lemmas: an isolated system that radiates, from the superpotential t³ φ(x) with φ a smooth bump, every row Σ_ν
  ∂T_μν/∂x_ν = 0 by Schwarz's theorem and 𝔍⃛ = diag(12 ∫φ, 0, 0) (`radiating_witness`). After reading it: every scalar
  invariant under orthogonal maps with the value of p. 164 at (1, 0, 0) is (28) at unit α (`S28_unique_invariant`), and
  off the unit sphere it is not fixed (`S28_not_unique_off_sphere`); the wave of (25), (26) satisfies (5) and (6) with T
  = 0 (`aProper_lin`, `div5x_mw`, `box6x_mw`, `waveTT_vacuum`, `wave27_vacuum`); `ext20`'s description needs A symmetric
  (`ext20_nonsymm`); the earlier total exceeds the mean of its directional value by ϰ/80π times the bracket of (30)
  (`earlier_gap`); and `dmean` is the mean for Mathlib's surface measure `volume.toSphere` (`map_dir`,
  `dmean_eq_toSphere`).
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)
open Matrix Finset Filter Topology MeasureTheory
open scoped ContDiff

namespace Einstein1918.Gravitationswellen

/-! ## Points of space-time -/

@[simp]
theorem pt3_zero (x : Sp) (t : ℝ) : pt3 x t 0 = x 0 := rfl
@[simp]
theorem pt3_one (x : Sp) (t : ℝ) : pt3 x t 1 = x 1 := rfl
@[simp]
theorem pt3_two (x : Sp) (t : ℝ) : pt3 x t 2 = x 2 := rfl
@[simp]
theorem pt3_three (x : Sp) (t : ℝ) : pt3 x t 3 = t := rfl

theorem pt3_castSucc (x : Sp) (t : ℝ) (i : Fin 3) : pt3 x t i.castSucc = x i := by
  fin_cases i <;> rfl

theorem sp3_pt3 (x : Sp) (t : ℝ) : sp3 (pt3 x t) = x := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> rfl

theorem pt3_sp3 (y : Pt) : pt3 (sp3 y) (y 3) = y := by
  funext i; fin_cases i <;> rfl

/-- The spatial part of `pt3` as a continuous linear map. -/
noncomputable def L3 : Sp →L[ℝ] Pt :=
  ContinuousLinearMap.pi fun i : Fin 4 =>
    if h : (i : ℕ) < 3 then EuclideanSpace.proj (⟨i, h⟩ : Fin 3) else 0

theorem pt3_eq (x : Sp) (t : ℝ) : pt3 x t = L3 x + t • Pi.single 3 1 := by
  funext i; fin_cases i <;> simp [pt3, L3]

theorem L3_single (k : Fin 3) : L3 (EuclideanSpace.single k 1) = Pi.single k.castSucc 1 := by
  funext i; fin_cases k <;> fin_cases i <;> simp [L3]

theorem hasFDerivAt_pt3 (x : Sp) (t : ℝ) : HasFDerivAt (fun z : Sp => pt3 z t) L3 x := by
  have : (fun z : Sp => pt3 z t) = fun z => L3 z + t • Pi.single 3 1 := funext fun z => pt3_eq z t
  rw [this]; exact L3.hasFDerivAt.add_const _

theorem hasDerivAt_pt3 (x : Sp) (s : ℝ) : HasDerivAt (fun r : ℝ => pt3 x r) (Pi.single 3 1) s := by
  have : (fun r : ℝ => pt3 x r) = fun r => L3 x + r • Pi.single 3 1 := funext fun r => pt3_eq x r
  rw [this]
  simpa using ((hasDerivAt_id s).smul_const (Pi.single 3 (1 : ℝ) : Pt)).const_add (L3 x)

theorem continuous_pt3 : Continuous fun p : Sp × ℝ => pt3 p.1 p.2 := by
  have : (fun p : Sp × ℝ => pt3 p.1 p.2) = fun p => L3 p.1 + p.2 • Pi.single 3 1 :=
    funext fun p => pt3_eq p.1 p.2
  rw [this]; fun_prop

theorem continuous_sp3 : Continuous sp3 := by
  unfold sp3
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> exact continuous_apply _

/-! ## Fields that vanish far from the origin -/

theorem eventually_zero_far {E : Type*} [Zero E] {F : Pt → E} {a : ℝ}
    (hF : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) {y : Pt} (hy : a < ‖sp3 y‖) : F =ᶠ[𝓝 y] 0 := by
  have hopen : IsOpen {z : Pt | a < ‖sp3 z‖} := isOpen_lt continuous_const (continuous_norm.comp continuous_sp3)
  filter_upwards [hopen.mem_nhds hy] with z hz
  rw [← pt3_sp3 z]; exact hF _ _ hz

theorem fderiv_zero_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Pt → E} {a : ℝ}
    (hF : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (x : Sp) (s : ℝ) (hx : a < ‖x‖) :
    fderiv ℝ F (pt3 x s) = 0 := by
  have h := eventually_zero_far hF (y := pt3 x s) (by rwa [sp3_pt3])
  rw [h.fderiv_eq]; exact fderiv_const_apply 0

/-- ∂F/∂t along the fourth (time) axis for a field of any normed space. -/
noncomputable def dtE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Pt → E) (y : Pt) : E :=
  fderiv ℝ F y (Pi.single 3 1)

theorem dtE_zero_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Pt → E} {a : ℝ}
    (hF : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (x : Sp) (s : ℝ) (hx : a < ‖x‖) :
    dtE F (pt3 x s) = 0 := by
  simp [dtE, fderiv_zero_far hF x s hx]

theorem contDiff_dtE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Pt → E} {n : ℕ}
    (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (dtE F) := by
  have h : ContDiff ℝ n (fun y => fderiv ℝ F y) := hF.fderiv_right (by norm_cast)
  exact h.clm_apply contDiff_const

theorem continuous_dtE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Pt → E}
    (hF : ContDiff ℝ 1 F) : Continuous (dtE F) :=
  (contDiff_dtE (n := 0) (by simpa using hF)).continuous

theorem hasCompactSupport_slice {E : Type*} [NormedAddCommGroup E] {F : Pt → E} {a : ℝ}
    (hF : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) :
    HasCompactSupport fun x : Sp => F (pt3 x t) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Sp) a) fun x hx => hF x t (by simpa using hx)

theorem continuous_slice {E : Type*} [TopologicalSpace E] {F : Pt → E} (hF : Continuous F) (t : ℝ) :
    Continuous fun x : Sp => F (pt3 x t) :=
  hF.comp (continuous_pt3.comp (Continuous.prodMk_left t))

theorem integrable_slice {E : Type*} [NormedAddCommGroup E] {F : Pt → E} {a : ℝ} (hc : Continuous F)
    (hF : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) :
    Integrable (fun x : Sp => F (pt3 x t)) :=
  (continuous_slice hc t).integrable_of_hasCompactSupport (hasCompactSupport_slice hF t)

/-! ## The time derivative of a spatial integral -/

/-- d/dt ∫Φ(x, t) dV for Φ and ∂Φ/∂t jointly continuous and 0 outside |x| ≤ a. -/
theorem hasDerivAt_sintG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Φ Φ' : Sp → ℝ → E} {a : ℝ} (hc : Continuous fun p : Sp × ℝ => Φ p.1 p.2)
    (hc' : Continuous fun p : Sp × ℝ => Φ' p.1 p.2) (hd : ∀ x s, HasDerivAt (Φ x) (Φ' x s) s)
    (hz : ∀ x s, a < ‖x‖ → Φ x s = 0) (hz' : ∀ x s, a < ‖x‖ → Φ' x s = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ x : Sp, Φ x s) (∫ x : Sp, Φ' x t) t := by
  have hsl : ∀ s, Continuous fun x : Sp => Φ x s := fun s => hc.comp (Continuous.prodMk_left s)
  have hsl' : ∀ s, Continuous fun x : Sp => Φ' x s := fun s => hc'.comp (Continuous.prodMk_left s)
  have hK : IsCompact (Metric.closedBall (0 : Sp) a ×ˢ Metric.closedBall t 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc'.continuousOn
  have hbint : Integrable (Set.indicator (Metric.closedBall (0 : Sp) a) fun _ => C) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  have hint : Integrable fun x : Sp => Φ x t :=
    (hsl t).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Sp) a) fun x hx => hz x t (by simpa using hx))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Sp))
    (F := fun s x => Φ x s) (F' := fun s x => Φ' x s) (x₀ := t)
    (bound := Set.indicator (Metric.closedBall (0 : Sp) a) fun _ => C)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hsl s).aestronglyMeasurable) hint (hsl' t).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => by
      by_cases hx : x ∈ Metric.closedBall (0 : Sp) a
      · rw [Set.indicator_of_mem hx]
        exact hC (x, s) ⟨hx, Metric.ball_subset_closedBall hs⟩
      · rw [Set.indicator_of_notMem hx, hz' x s (by simpa using hx), norm_zero])
    hbint (Eventually.of_forall fun x s _ => hd x s)
  exact key.2

theorem hasDerivAt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Pt → E}
    (hF : ContDiff ℝ 1 F) (x : Sp) (s : ℝ) : HasDerivAt (fun r => F (pt3 x r)) (dtE F (pt3 x s)) s :=
  (hF.differentiable one_ne_zero (pt3 x s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pt3 x s)

theorem continuous_pt3fun {E : Type*} [TopologicalSpace E] {F : Pt → E} (hF : Continuous F) :
    Continuous fun p : Sp × ℝ => F (pt3 p.1 p.2) := hF.comp continuous_pt3

theorem continuous_coord (i : Fin 3) : Continuous fun x : Sp => x i :=
  (PiLp.continuous_apply 2 _ i)

/-- d/dt ∫ w(x) F(x, t) dV = ∫ w(x) ∂F/∂t dV for a continuous weight w (real or complex fields). -/
theorem hasDerivAt_wint {𝕜 : Type*} [RCLike 𝕜] {F : Pt → 𝕜} {w : Sp → 𝕜} {a : ℝ} (hF : ContDiff ℝ 1 F)
    (hw : Continuous w) (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ x : Sp, w x * F (pt3 x s)) (∫ x : Sp, w x * dtE F (pt3 x t)) t := by
  refine hasDerivAt_sintG (Φ := fun x s => w x * F (pt3 x s)) (Φ' := fun x s => w x * dtE F (pt3 x s)) (a := a)
    ((hw.comp continuous_fst).mul (continuous_pt3fun hF.continuous))
    ((hw.comp continuous_fst).mul (continuous_pt3fun (continuous_dtE hF)))
    (fun x s => (hasDerivAt_slice hF x s).const_mul (w x))
    (fun x s hx => by simp [hz x s hx]) (fun x s hx => by simp [dtE_zero_far hz x s hx]) t

theorem hasDerivAt_sint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Pt → E} {a : ℝ} (hF : ContDiff ℝ 1 F) (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ x : Sp, F (pt3 x s)) (∫ x : Sp, dtE F (pt3 x t)) t := by
  refine hasDerivAt_sintG (Φ := fun x s => F (pt3 x s)) (Φ' := fun x s => dtE F (pt3 x s)) (a := a)
    (continuous_pt3fun hF.continuous) (continuous_pt3fun (continuous_dtE hF)) (fun x s => hasDerivAt_slice hF x s)
    (fun x s hx => hz x s hx) (fun x s hx => dtE_zero_far hz x s hx) t

theorem dtE_eq_pdc (F : Pt → ℂ) (y : Pt) : dtE F y = pdc F 3 y := rfl

theorem deriv_vint {F : Pt → ℂ} {a : ℝ} (hF : ContDiff ℝ 1 F)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) :
    deriv (vint F) t = vint (pdc F 3) t :=
  (hasDerivAt_sint hF hz t).deriv

theorem dx4_vint {F : Pt → ℂ} {a : ℝ} (hF : ContDiff ℝ 1 F)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) :
    dx4 (vint F) t = -Complex.I * vint (pdc F 3) t := by
  rw [dx4, deriv_vint hF hz]

/-! ## Partial integration in space -/

theorem fderiv_slice (F : Pt → ℂ) (t : ℝ) (x : Sp) (hF : DifferentiableAt ℝ F (pt3 x t)) (k : Fin 3) :
    fderiv ℝ (fun z : Sp => F (pt3 z t)) x (EuclideanSpace.single k 1) = pdc F k.castSucc (pt3 x t) := by
  have h : HasFDerivAt (fun z : Sp => F (pt3 z t)) ((fderiv ℝ F (pt3 x t)).comp L3) x :=
    hF.hasFDerivAt.comp x (hasFDerivAt_pt3 x t)
  rw [h.fderiv, ContinuousLinearMap.comp_apply, L3_single]
  rfl

theorem integral_mul_pdc {F : Pt → ℂ} {w : Sp → ℂ} {a : ℝ} (hF : ContDiff ℝ 1 F) (hw : ContDiff ℝ 1 w)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) (k : Fin 3) (c : Fin 4) (hkc : k.castSucc = c) :
    ∫ x : Sp, w x * pdc F c (pt3 x t)
      = -∫ x : Sp, fderiv ℝ w x (EuclideanSpace.single k 1) * F (pt3 x t) := by
  subst hkc
  have hFd : ∀ y, DifferentiableAt ℝ F y := fun y => hF.differentiable one_ne_zero y
  have hg : ContDiff ℝ 1 fun z : Sp => F (pt3 z t) := hF.comp (by
    have : (fun z : Sp => pt3 z t) = fun z => L3 z + t • Pi.single 3 1 := funext fun z => pt3_eq z t
    rw [this]; exact L3.contDiff.add contDiff_const)
  have h1 : (fun x : Sp => w x * pdc F k.castSucc (pt3 x t))
      = fun x => w x * fderiv ℝ (fun z : Sp => F (pt3 z t)) x (EuclideanSpace.single k 1) :=
    funext fun x => by rw [fderiv_slice F t x (hFd _) k]
  rw [h1]
  have hpc : Continuous fun x : Sp => pdc F k.castSucc (pt3 x t) :=
    continuous_slice ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const) t
  have hpz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → pdc F k.castSucc (pt3 x s) = 0 := fun x s hx => by
    simp [pdc, fderiv_zero_far hz x s hx]
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact (((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (continuous_slice hF.continuous t))
      |>.integrable_of_hasCompactSupport (hasCompactSupport_slice hz t).mul_left
  · have : (fun x : Sp => w x * fderiv ℝ (fun z : Sp => F (pt3 z t)) x (EuclideanSpace.single k 1))
        = fun x => w x * pdc F k.castSucc (pt3 x t) := (h1.symm)
    rw [this]
    exact (hw.continuous.mul hpc).integrable_of_hasCompactSupport (hasCompactSupport_slice hpz t).mul_left
  · exact (hw.continuous.mul (continuous_slice hF.continuous t)).integrable_of_hasCompactSupport
      (hasCompactSupport_slice hz t).mul_left
  · exact fun x _ => hw.differentiable one_ne_zero x
  · exact fun x _ => hg.differentiable one_ne_zero x

/-! ## Weights and the weighted divergence -/

theorem coordC_eq (j : Fin 3) :
    (fun z : Sp => ((z j : ℝ) : ℂ)) = Complex.ofRealCLM.comp (EuclideanSpace.proj j) := by
  funext z; simp

theorem contDiff_coordC (j : Fin 3) : ContDiff ℝ 1 fun z : Sp => ((z j : ℝ) : ℂ) := by
  rw [coordC_eq]; exact ContinuousLinearMap.contDiff _

theorem fderiv_coordC (j k : Fin 3) (x : Sp) :
    fderiv ℝ (fun z : Sp => ((z j : ℝ) : ℂ)) x (EuclideanSpace.single k 1) = if j = k then 1 else 0 := by
  rw [coordC_eq, ContinuousLinearMap.fderiv]
  by_cases h : j = k <;> simp [h]

theorem contDiff_coord2C (i j : Fin 3) : ContDiff ℝ 1 fun z : Sp => ((z i : ℝ) : ℂ) * ((z j : ℝ) : ℂ) :=
  (contDiff_coordC i).mul (contDiff_coordC j)

theorem fderiv_coord2C (i j k : Fin 3) (x : Sp) :
    fderiv ℝ (fun z : Sp => ((z i : ℝ) : ℂ) * ((z j : ℝ) : ℂ)) x (EuclideanSpace.single k 1)
      = (if i = k then 1 else 0) * ((x j : ℝ) : ℂ) + ((x i : ℝ) : ℂ) * (if j = k then 1 else 0) := by
  have hi := (contDiff_coordC i).differentiable one_ne_zero x
  have hj := (contDiff_coordC j).differentiable one_ne_zero x
  rw [(hi.hasFDerivAt.fun_mul hj.hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, fderiv_coordC]
  ring

theorem integrable_w_pdc {F : Pt → ℂ} {w : Sp → ℂ} {a : ℝ} (hF : ContDiff ℝ 1 F) (hw : Continuous w)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (c : Fin 4) (t : ℝ) :
    Integrable fun x : Sp => w x * pdc F c (pt3 x t) := by
  have hpz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → pdc F c (pt3 x s) = 0 := fun x s hx => by
    simp [pdc, fderiv_zero_far hz x s hx]
  exact (hw.mul (continuous_slice ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const) t))
    |>.integrable_of_hasCompactSupport (hasCompactSupport_slice hpz t).mul_left

theorem integrable_w_F {F : Pt → ℂ} {w : Sp → ℂ} {a : ℝ} (hF : Continuous F) (hw : Continuous w)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) :
    Integrable fun x : Sp => w x * F (pt3 x t) :=
  (hw.mul (continuous_slice hF t)).integrable_of_hasCompactSupport (hasCompactSupport_slice hz t).mul_left

theorem isoSys_one {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : isoSys T a) (μ ν : Fin 4) : ContDiff ℝ 1 (T μ ν) :=
  (hT.1 μ ν).of_le (by norm_num)

/-- ∫ w Σ_ν ∂T_μν/∂x_ν dV = −Σ_k ∫ ∂_k w T_μk dV − i ∫ w ∂T_μ4/∂t dV. -/
theorem integral_w_divT {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : isoSys T a) {w : Sp → ℂ}
    (hw : ContDiff ℝ 1 w) (μ : Fin 4) (t : ℝ) :
    ∫ x : Sp, w x * divT T μ (pt3 x t)
      = -(∫ x : Sp, fderiv ℝ w x (EuclideanSpace.single 0 1) * T μ 0 (pt3 x t))
        - (∫ x : Sp, fderiv ℝ w x (EuclideanSpace.single 1 1) * T μ 1 (pt3 x t))
        - (∫ x : Sp, fderiv ℝ w x (EuclideanSpace.single 2 1) * T μ 2 (pt3 x t))
        - Complex.I * ∫ x : Sp, w x * pdc (T μ 3) 3 (pt3 x t) := by
  have hz : ∀ ν, ∀ (x : Sp) (s : ℝ), a < ‖x‖ → T μ ν (pt3 x s) = 0 := fun ν => hT.2.2 μ ν
  have hwc := hw.continuous
  have hsplit : (fun x : Sp => w x * divT T μ (pt3 x t))
      = fun x => w x * pdc (T μ 0) 0 (pt3 x t) + w x * pdc (T μ 1) 1 (pt3 x t)
          + w x * pdc (T μ 2) 2 (pt3 x t) + (-Complex.I) * (w x * pdc (T μ 3) 3 (pt3 x t)) := by
    funext x; simp only [divT, Fin.sum_univ_four, pdx]; simp; ring
  rw [hsplit, integral_add, integral_add, integral_add, integral_const_mul,
    integral_mul_pdc (isoSys_one hT μ 0) hw (hz 0) t 0 0 rfl,
    integral_mul_pdc (isoSys_one hT μ 1) hw (hz 1) t 1 1 rfl,
    integral_mul_pdc (isoSys_one hT μ 2) hw (hz 2) t 2 2 rfl]
  · ring
  all_goals first
    | exact integrable_w_pdc (isoSys_one hT μ _) hwc (hz _) _ t
    | exact (integrable_w_pdc (isoSys_one hT μ _) hwc (hz _) _ t).const_mul _
    | exact ((integrable_w_pdc (isoSys_one hT μ _) hwc (hz _) _ t).add
        (integrable_w_pdc (isoSys_one hT μ _) hwc (hz _) _ t))
    | exact (((integrable_w_pdc (isoSys_one hT μ _) hwc (hz _) _ t).add
        (integrable_w_pdc (isoSys_one hT μ _) hwc (hz _) _ t)).add
        (integrable_w_pdc (isoSys_one hT μ _) hwc (hz _) _ t))

/-- d/dx₄ ∫ w F dV = −i ∫ w ∂F/∂t dV. -/
theorem dx4_wint {F : Pt → ℂ} {w : Sp → ℂ} {a : ℝ} (hF : ContDiff ℝ 1 F) (hw : Continuous w)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) :
    dx4 (fun s => ∫ x : Sp, w x * F (pt3 x s)) t = -Complex.I * ∫ x : Sp, w x * pdc F 3 (pt3 x t) := by
  rw [dx4, (hasDerivAt_wint hF hw hz t).deriv]; rfl

/-! ## The rows of p. 162 -/

theorem vint_weight (F : Pt → ℂ) (W : Pt → ℂ) (w : Sp → ℂ) (hW : ∀ (x : Sp) (s : ℝ), W (pt3 x s) = w x) :
    vint (fun y => W y * F y) = fun s => ∫ x : Sp, w x * F (pt3 x s) := by
  funext s; simp only [vint, hW]

theorem vint_const_mul (c : ℂ) (F : Pt → ℂ) (t : ℝ) : vint (fun y => c * F y) t = c * vint F t := by
  simp only [vint]; exact integral_const_mul c _

theorem dx4_add {f g : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    dx4 (fun s => f s + g s) t = dx4 f t + dx4 g t := by
  unfold dx4; rw [deriv_fun_add hf hg]; ring

theorem differentiableAt_wint {F : Pt → ℂ} {w : Sp → ℂ} {a : ℝ} (hF : ContDiff ℝ 1 F) (hw : Continuous w)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) :
    DifferentiableAt ℝ (fun s => ∫ x : Sp, w x * F (pt3 x s)) t :=
  (hasDerivAt_wint hF hw hz t).differentiableAt

/-- `EqMom162` (i) with the weight index in `Fin 3`. -/
theorem eqMom_i {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : isoSys T a) (μ : Fin 4) (j : Fin 3) (t : ℝ) :
    vint (fun y => ((y j.castSucc : ℝ) : ℂ) * divT T μ y) t
      = -vint (T μ j.castSucc) t + dx4 (vint fun y => ((y j.castSucc : ℝ) : ℂ) * T μ 3 y) t := by
  have hW : ∀ (x : Sp) (s : ℝ), ((pt3 x s j.castSucc : ℝ) : ℂ) = ((x j : ℝ) : ℂ) := fun x s => by
    rw [pt3_castSucc]
  rw [vint_weight _ _ _ hW, vint_weight _ _ _ hW]
  beta_reduce
  rw [dx4_wint (isoSys_one hT μ 3) (contDiff_coordC j).continuous (hT.2.2 μ 3) t,
    integral_w_divT hT (contDiff_coordC j) μ t]
  simp only [fderiv_coordC]
  fin_cases j <;> simp [vint] <;> ring

theorem integrable_TT {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : isoSys T a) (μ ν : Fin 4) {w : Sp → ℂ}
    (hw : Continuous w) (t : ℝ) : Integrable fun x : Sp => w x * T μ ν (pt3 x t) :=
  integrable_w_F (isoSys_one hT μ ν).continuous hw (hT.2.2 μ ν) t

theorem divT_far {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : isoSys T a) (μ : Fin 4) (x : Sp) (s : ℝ)
    (hx : a < ‖x‖) : divT T μ (pt3 x s) = 0 := by
  simp [divT, pdx, pdc, fderiv_zero_far (hT.2.2 μ _) x s hx]

theorem eqMom_ii {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : isoSys T a) (t : ℝ) :
    vint (fun y => 1 / 2 * ((y 2 : ℝ) : ℂ) * divT T 1 y) t + vint (fun y => 1 / 2 * ((y 1 : ℝ) : ℂ) * divT T 2 y) t
      = -vint (T 1 2) t + 1 / 2 * dx4 (vint fun y => ((y 2 : ℝ) : ℂ) * T 1 3 y + ((y 1 : ℝ) : ℂ) * T 2 3 y) t := by
  have h1 := eqMom_i hT 1 2 t
  have h2 := eqMom_i hT 2 1 t
  have e1 : (fun y : Pt => 1 / 2 * ((y 2 : ℝ) : ℂ) * divT T 1 y)
      = fun y => 1 / 2 * (((y (2 : Fin 3).castSucc : ℝ) : ℂ) * divT T 1 y) := by funext y; simp; ring
  have e2 : (fun y : Pt => 1 / 2 * ((y 1 : ℝ) : ℂ) * divT T 2 y)
      = fun y => 1 / 2 * (((y (1 : Fin 3).castSucc : ℝ) : ℂ) * divT T 2 y) := by funext y; simp; ring
  have hsum : (vint fun y => ((y 2 : ℝ) : ℂ) * T 1 3 y + ((y 1 : ℝ) : ℂ) * T 2 3 y)
      = fun s => (∫ x : Sp, ((x 2 : ℝ) : ℂ) * T 1 3 (pt3 x s)) + ∫ x : Sp, ((x 1 : ℝ) : ℂ) * T 2 3 (pt3 x s) := by
    funext s
    simp only [vint, pt3_one, pt3_two]
    exact integral_add (integrable_TT hT 1 3 (contDiff_coordC 2).continuous s)
      (integrable_TT hT 2 3 (contDiff_coordC 1).continuous s)
  rw [e1, e2, vint_const_mul, vint_const_mul, h1, h2, hsum,
    dx4_add (differentiableAt_wint (isoSys_one hT 1 3) (contDiff_coordC 2).continuous (hT.2.2 1 3) t)
      (differentiableAt_wint (isoSys_one hT 2 3) (contDiff_coordC 1).continuous (hT.2.2 2 3) t),
    vint_weight _ _ _ (fun x s => by rw [pt3_castSucc]), vint_weight _ _ _ (fun x s => by rw [pt3_castSucc])]
  have hs : T 2 1 = T 1 2 := hT.2.1 2 1
  simp only [Fin.isValue, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
    show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl, hs]
  ring

theorem vint_zero_of (F : Pt → ℂ) (t : ℝ) (h : ∀ y, F y = 0) : vint F t = 0 := by
  simp [vint, h]

theorem eqMom162 : EqMom162 := by
  refine ⟨?_, fun T a hT t => eqMom_ii hT t, ?_, ?_⟩
  · intro T a hT μ j hj t
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
    exact eqMom_i hT μ j' t
  · intro T a hT hd1 hd2 t
    have h := eqMom_ii hT t
    rw [vint_zero_of _ t (fun y => by rw [hd1]; ring), vint_zero_of _ t (fun y => by rw [hd2]; ring)] at h
    rw [← h]; ring
  · intro T a μ σ hT hσ
    have h := hσ (pt3 (WithLp.toLp 2 ![|a| + 1, 0, 0]) 0)
    rw [divT_far hT μ _ 0 (by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]
      rw [Real.sqrt_sq (by positivity)]
      linarith [le_abs_self a])] at h
    exact h.symm

/-- The energy row multiplied by x_i x_j and integrated. -/
theorem eqEn_ij {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : isoSys T a) (i j : Fin 3) (t : ℝ) :
    vint (fun y => ((y i.castSucc : ℝ) : ℂ) * ((y j.castSucc : ℝ) : ℂ) * divT T 3 y) t
      = -((∫ x : Sp, ((x j : ℝ) : ℂ) * T 3 i.castSucc (pt3 x t)) + ∫ x : Sp, ((x i : ℝ) : ℂ) * T 3 j.castSucc (pt3 x t))
        + dx4 (vint fun y => ((y i.castSucc : ℝ) : ℂ) * ((y j.castSucc : ℝ) : ℂ) * T 3 3 y) t := by
  have hW : ∀ (x : Sp) (s : ℝ), ((pt3 x s i.castSucc : ℝ) : ℂ) * ((pt3 x s j.castSucc : ℝ) : ℂ)
      = ((x i : ℝ) : ℂ) * ((x j : ℝ) : ℂ) := fun x s => by rw [pt3_castSucc, pt3_castSucc]
  rw [vint_weight _ _ _ hW, vint_weight _ _ _ hW]
  beta_reduce
  rw [dx4_wint (isoSys_one hT 3 3) (contDiff_coord2C i j).continuous (hT.2.2 3 3) t,
    integral_w_divT hT (contDiff_coord2C i j) 3 t]
  simp only [fderiv_coord2C]
  fin_cases i <;> fin_cases j <;> simp
  all_goals first | ring1 | (simp only [← two_mul, mul_assoc, MeasureTheory.integral_const_mul]; ring1)

theorem deriv_ofReal_comp (f : ℝ → ℝ) : deriv (fun s => ((f s : ℝ) : ℂ)) = fun s => ((deriv f s : ℝ) : ℂ) := by
  funext s
  by_cases h : DifferentiableAt ℝ f s
  · exact h.hasDerivAt.ofReal_comp.deriv
  · rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt]
    · simp
    · intro h'
      apply h
      have := Complex.reCLM.differentiableAt.comp s h'
      simpa [Function.comp_def] using this

theorem dx4_dx4 (f : ℝ → ℂ) (t : ℝ) : dx4 (dx4 f) t = -deriv (deriv f) t := by
  have : dx4 f = fun s => -Complex.I * deriv f s := rfl
  rw [dx4, this, deriv_const_mul_field']
  linear_combination (deriv (deriv f) t) * Complex.I_mul_I

/-- ∫T_ij dV = ½ d²/dx₄² ∫x_i x_j T₄₄ dV for an isolated system with the momentum and energy equations. -/
theorem virial {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : isoSys T a) (hd : ∀ μ y, divT T μ y = 0)
    (i j : Fin 3) (t : ℝ) :
    vint (T i.castSucc j.castSucc) t
      = 1 / 2 * dx4 (dx4 (vint fun y => ((y i.castSucc : ℝ) : ℂ) * ((y j.castSucc : ℝ) : ℂ) * T 3 3 y)) t := by
  have hA : ∀ (k l : Fin 3) (s : ℝ), vint (T k.castSucc l.castSucc) s
      = dx4 (fun r => ∫ x : Sp, ((x l : ℝ) : ℂ) * T k.castSucc 3 (pt3 x r)) s := by
    intro k l s
    have h := eqMom_i hT k.castSucc l s
    rw [vint_zero_of _ s (fun y => by rw [hd]; ring),
      vint_weight _ _ _ (fun x r => by rw [pt3_castSucc])] at h
    linear_combination h
  have hB : ∀ s : ℝ, (∫ x : Sp, ((x j : ℝ) : ℂ) * T 3 i.castSucc (pt3 x s))
        + (∫ x : Sp, ((x i : ℝ) : ℂ) * T 3 j.castSucc (pt3 x s))
      = dx4 (vint fun y => ((y i.castSucc : ℝ) : ℂ) * ((y j.castSucc : ℝ) : ℂ) * T 3 3 y) s := by
    intro s
    have h := eqEn_ij hT i j s
    rw [vint_zero_of _ s (fun y => by rw [hd]; ring)] at h
    linear_combination h
  have hs : T j.castSucc i.castSucc = T i.castSucc j.castSucc := hT.2.1 _ _
  have hfun : (fun s => (∫ x : Sp, ((x j : ℝ) : ℂ) * T i.castSucc 3 (pt3 x s))
        + ∫ x : Sp, ((x i : ℝ) : ℂ) * T j.castSucc 3 (pt3 x s))
      = dx4 (vint fun y => ((y i.castSucc : ℝ) : ℂ) * ((y j.castSucc : ℝ) : ℂ) * T 3 3 y) := by
    funext s; rw [← hB s, hT.2.1 i.castSucc 3, hT.2.1 j.castSucc 3]
  have hsum : vint (T i.castSucc j.castSucc) t
      = 1 / 2 * dx4 (fun s => (∫ x : Sp, ((x j : ℝ) : ℂ) * T i.castSucc 3 (pt3 x s))
          + ∫ x : Sp, ((x i : ℝ) : ℂ) * T j.castSucc 3 (pt3 x s)) t := by
    rw [dx4_add (differentiableAt_wint (isoSys_one hT _ 3) (contDiff_coordC j).continuous (hT.2.2 _ 3) t)
      (differentiableAt_wint (isoSys_one hT _ 3) (contDiff_coordC i).continuous (hT.2.2 _ 3) t),
      ← hA i j t, ← hA j i t, hs]
    ring
  rw [hsum, hfun]

theorem eqEnergy162 : EqEnergy162 := by
  have key : ∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → ∀ t : ℝ,
      vint (fun y => 1 / 2 * ((y 1 : ℝ) : ℂ) * ((y 2 : ℝ) : ℂ) * divT T 3 y) t
        = -(1 / 2) * vint (fun y => ((y 2 : ℝ) : ℂ) * T 3 1 y + ((y 1 : ℝ) : ℂ) * T 3 2 y) t
          + 1 / 2 * dx4 (vint fun y => ((y 1 : ℝ) : ℂ) * ((y 2 : ℝ) : ℂ) * T 3 3 y) t := by
    intro T a hT t
    have h := eqEn_ij hT 1 2 t
    have e1 : (fun y : Pt => 1 / 2 * ((y 1 : ℝ) : ℂ) * ((y 2 : ℝ) : ℂ) * divT T 3 y)
        = fun y => 1 / 2 * (((y (1 : Fin 3).castSucc : ℝ) : ℂ) * ((y (2 : Fin 3).castSucc : ℝ) : ℂ) * divT T 3 y) := by
      funext y; simp; ring
    have e2 : vint (fun y => ((y 2 : ℝ) : ℂ) * T 3 1 y + ((y 1 : ℝ) : ℂ) * T 3 2 y) t
        = (∫ x : Sp, ((x 2 : ℝ) : ℂ) * T 3 1 (pt3 x t)) + ∫ x : Sp, ((x 1 : ℝ) : ℂ) * T 3 2 (pt3 x t) := by
      simp only [vint, pt3_one, pt3_two]
      exact integral_add (integrable_TT hT 3 1 (contDiff_coordC 2).continuous t)
        (integrable_TT hT 3 2 (contDiff_coordC 1).continuous t)
    rw [e1, vint_const_mul, h, e2]
    simp only [show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl]
    ring
  refine ⟨key, ?_⟩
  intro T a hT hd t
  have h := key T a hT t
  rw [vint_zero_of _ t (fun y => by rw [hd]; ring)] at h
  rw [← h]

theorem vint_T33_rho {T : Fin 4 → Fin 4 → Pt → ℂ} {ρ : Pt → ℝ} (hρ : ∀ y, T 3 3 y = -(ρ y : ℂ)) (i j : Fin 3) :
    (vint fun y => ((y i.castSucc : ℝ) : ℂ) * ((y j.castSucc : ℝ) : ℂ) * T 3 3 y)
      = fun s => -((Jm ρ i j s : ℝ) : ℂ) := by
  funext s
  simp only [vint, Jm, hρ, pt3_castSucc]
  rw [← integral_complex_ofReal, ← integral_neg]
  congr 1; funext x; push_cast; ring

theorem eq22_ij {T : Fin 4 → Fin 4 → Pt → ℂ} {ρ : Pt → ℝ} {a : ℝ} (hT : isoSys T a) (hd : ∀ μ y, divT T μ y = 0)
    (hρ : ∀ y, T 3 3 y = -(ρ y : ℂ)) (i j : Fin 3) (t : ℝ) :
    vint (T i.castSucc j.castSucc) t = ((1 / 2 * deriv (deriv (Jm ρ i j)) t : ℝ) : ℂ) := by
  rw [virial hT hd i j t, vint_T33_rho hρ i j, dx4_dx4]
  have : (fun s => -((Jm ρ i j s : ℝ) : ℂ)) = fun s => (((-Jm ρ i j s) : ℝ) : ℂ) := by funext s; push_cast; rfl
  rw [this, deriv_ofReal_comp, deriv_ofReal_comp]
  have h2 : deriv (deriv fun s => -Jm ρ i j s) t = -deriv (deriv (Jm ρ i j)) t := by
    rw [deriv.fun_neg', deriv.fun_neg]
  beta_reduce
  rw [h2]; push_cast; ring

theorem eq22 : Eq22 := by
  refine ⟨?_, dx4_dx4, ?_⟩
  · intro T a hT hd t
    exact virial hT hd 1 2 t
  · intro T ρ a hT hd hρ t
    have h12 := eq22_ij hT hd hρ 1 2 t
    have h11 := eq22_ij hT hd hρ 1 1 t
    have h22 := eq22_ij hT hd hρ 2 2 t
    refine ⟨h12, ?_, fun i j => eq22_ij hT hd hρ i j t⟩
    have : vint (fun y => T 1 1 y - T 2 2 y) t = vint (T 1 1) t - vint (T 2 2) t := by
      simp only [vint]
      exact integral_sub (integrable_slice (isoSys_one hT 1 1).continuous (hT.2.2 1 1) t)
        (integrable_slice (isoSys_one hT 2 2).continuous (hT.2.2 2 2) t)
    rw [this, show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
      h11, h22]
    push_cast; ring


/-! ## Waves in t − x₁ -/

/-- z ↦ z₄ − z₁ in the real coordinates (t − x₁) as a continuous linear map. -/
noncomputable def projV : Pt →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3
    - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0

/-- ∂(t − x₁)/∂x_l with x₄ = it: (−1, 0, 0, −i). -/
noncomputable def cv : Fin 4 → ℂ := ![-1, 0, 0, -Complex.I]

theorem pdx_tw (g : ℝ → ℂ) (y : Pt) (hg : DifferentiableAt ℝ g (y 3 - y 0)) (l : Fin 4) :
    pdx (fun z : Pt => g (z 3 - z 0)) l y = cv l * deriv g (y 3 - y 0) := by
  have hV : HasFDerivAt (fun z : Pt => z 3 - z 0) projV y :=
    (hasFDerivAt_apply (𝕜 := ℝ) 3 y).sub (hasFDerivAt_apply (𝕜 := ℝ) 0 y)
  have h : HasFDerivAt (fun z : Pt => g (z 3 - z 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g (y 3 - y 0))).comp projV) y :=
    hg.hasDerivAt.hasFDerivAt.comp y hV
  simp only [pdx, pdc, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  fin_cases l <;> simp [projV, cv]

theorem sum_cv_sq : ∑ l, cv l ^ 2 = 0 := by simp [Fin.sum_univ_four, cv]

/-- t_μσ of (9) for a wave whose array is M(t − x₁). -/
theorem t9x_mw (M : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ) (y : Pt)
    (h : ∀ α β, DifferentiableAt ℝ (fun s => M s α β) (y 3 - y 0)) (μ σ : Fin 4) :
    t9x (fun z => M (z 3 - z 0)) κ μ σ y
      = cv μ * cv σ * (∑ α, ∑ β, deriv (fun s => M s α β) (y 3 - y 0) ^ 2
          - 1 / 2 * (∑ α, deriv (fun s => M s α α) (y 3 - y 0)) ^ 2) / (4 * (κ : ℂ)) := by
  have htr : DifferentiableAt ℝ (fun s => ∑ α, M s α α) (y 3 - y 0) :=
    DifferentiableAt.fun_sum fun α _ => h α α
  have hdtr : deriv (fun s => ∑ α, M s α α) (y 3 - y 0) = ∑ α, deriv (fun s => M s α α) (y 3 - y 0) :=
    deriv_fun_sum fun α _ => h α α
  have hp : ∀ α β l, pdx (fun z : Pt => M (z 3 - z 0) α β) l y = cv l * deriv (fun s => M s α β) (y 3 - y 0) :=
    fun α β l => pdx_tw (fun s => M s α β) y (h α β) l
  have ht : trx (fun z => M (z 3 - z 0)) = fun z : Pt => (fun s => ∑ α, M s α α) (z 3 - z 0) := rfl
  simp only [t9x, hp, ht, pdx_tw _ y htr, hdtr]
  set D := fun α β => deriv (fun s => M s α β) (y 3 - y 0)
  set q := ∑ α, D α α
  have h1 : ∑ α, ∑ β, ∑ l, (cv l * D α β) ^ 2 = 0 := by
    have : ∀ α β, ∑ l, (cv l * D α β) ^ 2 = D α β ^ 2 * ∑ l, cv l ^ 2 := fun α β => by
      rw [Finset.mul_sum]; congr 1; funext l; ring
    simp [this, sum_cv_sq]
  have h2 : ∑ l, (cv l * q) ^ 2 = 0 := by
    have : ∑ l, (cv l * q) ^ 2 = q ^ 2 * ∑ l, cv l ^ 2 := by
      rw [Finset.mul_sum]; congr 1; funext l; ring
    rw [this, sum_cv_sq, mul_zero]
  have h3 : ∑ α, ∑ β, cv μ * D α β * (cv σ * D α β) = cv μ * cv σ * ∑ α, ∑ β, D α β ^ 2 := by
    rw [Finset.mul_sum]; congr 1; funext α; rw [Finset.mul_sum]; congr 1; funext β; ring
  rw [h1, h2, h3]
  ring

/-- Leg 40's t_μσ with x₄ = it for a wave whose array is M(t − x₁). -/
theorem t9errx_mw (M : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ) (y : Pt)
    (h : ∀ α β, DifferentiableAt ℝ (fun s => M s α β) (y 3 - y 0)) (μ σ : Fin 4) :
    t9errx (fun z => M (z 3 - z 0)) κ μ σ y
      = cv μ * cv σ * (∑ α, ∑ β, deriv (fun s => M s α β) (y 3 - y 0) ^ 2) / (4 * (κ : ℂ)) := by
  have hp : ∀ α β l, pdx (fun z : Pt => M (z 3 - z 0) α β) l y = cv l * deriv (fun s => M s α β) (y 3 - y 0) :=
    fun α β l => pdx_tw (fun s => M s α β) y (h α β) l
  simp only [t9errx, hp]
  set D := fun α β => deriv (fun s => M s α β) (y 3 - y 0)
  have h1 : ∑ α, ∑ β, ∑ l, (cv l * D α β) ^ 2 = 0 := by
    have : ∀ α β, ∑ l, (cv l * D α β) ^ 2 = D α β ^ 2 * ∑ l, cv l ^ 2 := fun α β => by
      rw [Finset.mul_sum]; congr 1; funext l; ring
    simp [this, sum_cv_sq]
  have h3 : ∑ α, ∑ β, cv μ * D α β * (cv σ * D α β) = cv μ * cv σ * ∑ α, ∑ β, D α β ^ 2 := by
    rw [Finset.mul_sum]; congr 1; funext α; rw [Finset.mul_sum]; congr 1; funext β; ring
  rw [h1, h3]
  ring

theorem eq27_i (κ : ℝ) (a b : ℝ → ℂ) (y : Pt) (hκ : κ ≠ 0) (ha : DifferentiableAt ℝ a (y 3 - y 0))
    (hb : DifferentiableAt ℝ b (y 3 - y 0)) :
    t9x (waveTT a b) κ 3 0 y / Complex.I
      = 1 / (2 * (κ : ℂ)) * (deriv a (y 3 - y 0) ^ 2 + deriv b (y 3 - y 0) ^ 2) := by
  have hM : ∀ α β, DifferentiableAt ℝ (fun s => aProper (a s) (b s) α β) (y 3 - y 0) := by
    intro α β
    fin_cases α <;> fin_cases β <;> simp [aProper, ha, hb]
  rw [show waveTT a b = fun z => (fun s => aProper (a s) (b s)) (z 3 - z 0) from rfl, t9x_mw _ κ y hM]
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  simp [Fin.sum_univ_four, aProper, cv]
  field_simp
  simp only [Complex.I_sq]
  ring

theorem eqEarlier_i (κ : ℝ) (g22 g23 g33 : ℝ → ℂ) (y : Pt) (hκ : κ ≠ 0) (h22 : DifferentiableAt ℝ g22 (y 3 - y 0))
    (h23 : DifferentiableAt ℝ g23 (y 3 - y 0)) (h33 : DifferentiableAt ℝ g33 (y 3 - y 0)) :
    t9errx (wave3 g22 g23 g33) κ 3 0 y / Complex.I
        = 1 / (4 * (κ : ℂ)) * (deriv g22 (y 3 - y 0) ^ 2 + 2 * deriv g23 (y 3 - y 0) ^ 2 + deriv g33 (y 3 - y 0) ^ 2)
      ∧ t9x (wave3 g22 g23 g33) κ 3 0 y / Complex.I
          = 1 / (2 * (κ : ℂ))
            * (((deriv g22 (y 3 - y 0) - deriv g33 (y 3 - y 0)) / 2) ^ 2 + deriv g23 (y 3 - y 0) ^ 2) := by
  set M : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun s => !![0, 0, 0, 0; 0, g22 s, g23 s, 0; 0, g23 s, g33 s, 0; 0, 0, 0, 0]
  have hM : ∀ α β, DifferentiableAt ℝ (fun s => M s α β) (y 3 - y 0) := by
    intro α β
    fin_cases α <;> fin_cases β <;> simp [M, h22, h23, h33]
  have hw : wave3 g22 g23 g33 = fun z => M (z 3 - z 0) := rfl
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  rw [hw, t9errx_mw M κ y hM, t9x_mw M κ y hM]
  constructor
  · simp [Fin.sum_univ_four, M, cv]
    field_simp
    simp only [Complex.I_sq]
    ring
  · simp [Fin.sum_univ_four, M, cv]
    field_simp
    simp only [Complex.I_sq]
    ring


/-! ## The moments 𝔍 and their time derivatives -/

theorem hasDerivAt_Jm {ρ : Pt → ℝ} {a : ℝ} (hρ : ContDiff ℝ 1 ρ) (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0)
    (i j : Fin 3) (t : ℝ) : HasDerivAt (Jm ρ i j) (Jm (dtE ρ) i j t) t :=
  hasDerivAt_wint (𝕜 := ℝ) (w := fun x : Sp => x i * x j) hρ ((continuous_coord i).mul (continuous_coord j)) hz t

theorem deriv_Jm {ρ : Pt → ℝ} {a : ℝ} (hρ : ContDiff ℝ 1 ρ) (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0)
    (i j : Fin 3) : deriv (Jm ρ i j) = Jm (dtE ρ) i j :=
  funext fun t => (hasDerivAt_Jm hρ hz i j t).deriv

theorem dtE_far {ρ : Pt → ℝ} {a : ℝ} (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) :
    ∀ (x : Sp) (s : ℝ), a < ‖x‖ → dtE ρ (pt3 x s) = 0 := fun x s hx => dtE_zero_far hz x s hx

theorem deriv2_Jm {ρ : Pt → ℝ} {a : ℝ} (hρ : ContDiff ℝ 3 ρ) (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0)
    (i j : Fin 3) : deriv (deriv (Jm ρ i j)) = Jm (dtE (dtE ρ)) i j := by
  have h1 : ContDiff ℝ 2 (dtE ρ) := contDiff_dtE (n := 2) hρ
  rw [deriv_Jm (hρ.of_le (by norm_num)) hz, deriv_Jm (h1.of_le (by norm_num)) (dtE_far hz)]

theorem J3_eq {ρ : Pt → ℝ} {a : ℝ} (hρ : ContDiff ℝ 3 ρ) (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0)
    (t : ℝ) : J3 ρ t = Matrix.of fun i j => Jm (dtE (dtE (dtE ρ))) i j t := by
  have h1 : ContDiff ℝ 2 (dtE ρ) := contDiff_dtE (n := 2) hρ
  have h2 : ContDiff ℝ 1 (dtE (dtE ρ)) := contDiff_dtE (n := 1) h1
  ext i j
  rw [J3, Matrix.of_apply, Matrix.of_apply, deriv2_Jm hρ hz, deriv_Jm h2 (dtE_far (dtE_far hz))]

theorem hasDerivAt_d2Jm {ρ : Pt → ℝ} {a : ℝ} (hρ : ContDiff ℝ 3 ρ)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) (i j : Fin 3) (t : ℝ) :
    HasDerivAt (deriv (deriv (Jm ρ i j))) (J3 ρ t i j) t := by
  have h1 : ContDiff ℝ 2 (dtE ρ) := contDiff_dtE (n := 2) hρ
  have h2 : ContDiff ℝ 1 (dtE (dtE ρ)) := contDiff_dtE (n := 1) h1
  rw [deriv2_Jm hρ hz, J3_eq hρ hz, Matrix.of_apply]
  exact hasDerivAt_Jm h2 (dtE_far (dtE_far hz)) i j t

theorem hasDerivAt_prof {ρ : Pt → ℝ} {a : ℝ} (hρ : ContDiff ℝ 3 ρ)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) (κ R : ℝ) (i j : Fin 3) (s : ℝ) :
    HasDerivAt (prof κ R ρ i j) ((-(κ / (4 * Real.pi * R)) * J3 ρ s i j : ℝ) : ℂ) s :=
  ((hasDerivAt_d2Jm hρ hz i j s).const_mul (-(κ / (4 * Real.pi * R)))).ofReal_comp

theorem eq25 : Eq25 := by
  intro T ρ κ a R hT hd hρ t
  have h : ∀ i j : Fin 3, far7a κ T R i.castSucc j.castSucc t = prof κ R ρ i j (t - R) := by
    intro i j
    rw [far7a, eq22_ij hT hd hρ i j (t - R), prof]
    push_cast
    ring
  refine ⟨h 1 2, ?_⟩
  rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, h 1 1, h 2 2]

theorem eq27 : Eq27 := by
  refine ⟨fun κ a b y hκ ha hb => eq27_i κ a b y hκ ha hb, ?_⟩
  intro ρ a κ R hρ hz hκ hR y
  set s := y 3 - y 0
  have hp := fun i j => hasDerivAt_prof hρ hz κ R i j s
  have ha : HasDerivAt (fun r => (prof κ R ρ 1 1 r - prof κ R ρ 2 2 r) / 2)
      ((((-(κ / (4 * Real.pi * R)) * J3 ρ s 1 1 : ℝ) : ℂ) - ((-(κ / (4 * Real.pi * R)) * J3 ρ s 2 2 : ℝ) : ℂ)) / 2) s :=
    ((hp 1 1).sub (hp 2 2)).div_const 2
  have hmain : t9x (wave27 κ R ρ) κ 3 0 y / Complex.I
      = ((κ / (32 * Real.pi ^ 2 * R ^ 2) * brk27 (J3 ρ s) : ℝ) : ℂ) := by
    rw [wave27, eq27_i κ _ _ y hκ ha.differentiableAt (hp 1 2).differentiableAt, ha.deriv, (hp 1 2).deriv, brk27]
    have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring
  refine ⟨hmain, ?_⟩
  rw [hmain]
  constructor
  · intro h
    have h' := Complex.ofReal_injective h
    have hpos : 0 < 64 * Real.pi ^ 2 * R ^ 2 := by positivity
    have : κ / (64 * Real.pi ^ 2 * R ^ 2) * brk27 (J3 ρ s) = 0 := by
      have e : κ / (32 * Real.pi ^ 2 * R ^ 2) = 2 * (κ / (64 * Real.pi ^ 2 * R ^ 2)) := by
        field_simp; ring
      rw [e] at h'; linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (div_ne_zero hκ hpos.ne')
    · exact h0
  · intro h; rw [h]; simp

theorem eqEarlier_ii {ρ : Pt → ℝ} {a : ℝ} (κ R : ℝ) (hρ : ContDiff ℝ 3 ρ)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) (hκ : κ ≠ 0) (y : Pt) :
    t9errx (wave3 (prof κ R ρ 1 1) (prof κ R ρ 1 2) (prof κ R ρ 2 2)) κ 3 0 y / Complex.I
      = ((κ / (64 * Real.pi ^ 2 * R ^ 2)
          * (J3 ρ (y 3 - y 0) 1 1 ^ 2 + 2 * J3 ρ (y 3 - y 0) 1 2 ^ 2 + J3 ρ (y 3 - y 0) 2 2 ^ 2) : ℝ) : ℂ) := by
  set s := y 3 - y 0
  have hp := fun i j => hasDerivAt_prof hρ hz κ R i j s
  rw [(eqEarlier_i κ _ _ _ y hκ (hp 1 1).differentiableAt (hp 1 2).differentiableAt (hp 2 2).differentiableAt).1,
    (hp 1 1).deriv, (hp 1 2).deriv, (hp 2 2).deriv]
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  push_cast
  have e : ∀ c : ℂ, 1 / (4 * (κ : ℂ)) * (-(κ / (4 * Real.pi * R)) * c) ^ 2
      = κ / (64 * Real.pi ^ 2 * R ^ 2) * c ^ 2 := fun c => by
    field_simp; ring
  rw [show ∀ u v w : ℂ, 1 / (4 * (κ : ℂ)) * ((-(κ / (4 * Real.pi * R)) * u) ^ 2
      + 2 * (-(κ / (4 * Real.pi * R)) * v) ^ 2 + (-(κ / (4 * Real.pi * R)) * w) ^ 2)
      = 1 / (4 * (κ : ℂ)) * (-(κ / (4 * Real.pi * R)) * u) ^ 2
        + 2 * (1 / (4 * (κ : ℂ)) * (-(κ / (4 * Real.pi * R)) * v) ^ 2)
        + 1 / (4 * (κ : ℂ)) * (-(κ / (4 * Real.pi * R)) * w) ^ 2 from fun u v w => by ring, e, e, e]
  ring


/-! ## Orthogonal maps of space -/

theorem mul_tQ {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ

theorem tQ_orth {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) : Qᵀᵀ * Qᵀ = 1 := by
  rw [Matrix.transpose_transpose]; exact mul_tQ hQ

theorem orthE_orthE (P Q : Matrix (Fin 3) (Fin 3) ℝ) (x : Sp) : orthE P (orthE Q x) = orthE (P * Q) x := by
  simp [orthE, Matrix.mulVec_mulVec]

theorem orthE_one (x : Sp) : orthE 1 x = x := by simp [orthE]

theorem dot_Q {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (u v : Fin 3 → ℝ) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

theorem norm_orthE {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (x : Sp) : ‖orthE Q x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have h := dot_Q hQ ⇑x ⇑x
  simp only [dotProduct] at h
  simpa [orthE, Real.norm_eq_abs, sq_abs, sq] using h

/-- x ↦ Qx as a linear isometry of space, for QᵀQ = 1. -/
noncomputable def oE (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) : Sp ≃ₗᵢ[ℝ] Sp where
  toFun := orthE Q
  invFun := orthE Qᵀ
  map_add' x y := by simp [orthE, Matrix.mulVec_add]
  map_smul' c x := by simp [orthE, Matrix.mulVec_smul]
  left_inv x := by rw [orthE_orthE, hQ, orthE_one]
  right_inv x := by rw [orthE_orthE, mul_tQ hQ, orthE_one]
  norm_map' x := norm_orthE hQ x

theorem oE_apply (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) (x : Sp) : oE Q hQ x = orthE Q x := rfl

theorem integral_orthE {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (g : Sp → ℝ) :
    ∫ x : Sp, g (orthE Q x) = ∫ x : Sp, g x :=
  (oE Q hQ).measurePreserving.integral_comp (oE Q hQ).toHomeomorph.measurableEmbedding g

theorem turn_pt3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (ρ : Pt → ℝ) (x : Sp) (t : ℝ) :
    turn Q ρ (pt3 x t) = ρ (pt3 (orthE Qᵀ x) t) := by
  simp only [turn, sp3_pt3, pt3_three]

theorem integrable_wR {F : Pt → ℝ} {w : Sp → ℝ} {a : ℝ} (hF : Continuous F) (hw : Continuous w)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → F (pt3 x s) = 0) (t : ℝ) :
    Integrable fun x : Sp => w x * F (pt3 x t) :=
  (hw.mul (continuous_slice hF t)).integrable_of_hasCompactSupport (hasCompactSupport_slice hz t).mul_left

theorem Jm_turn {ρ : Pt → ℝ} {a : ℝ} (hρ : Continuous ρ) (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (t : ℝ) :
    Matrix.of (fun i j => Jm (turn Q ρ) i j t) = Q * Matrix.of (fun i j => Jm ρ i j t) * Qᵀ := by
  ext i j
  have h1 : Jm (turn Q ρ) i j t = ∫ x : Sp, (orthE Q x) i * (orthE Q x) j * ρ (pt3 x t) := by
    rw [Jm]
    simp only [turn_pt3]
    rw [← integral_orthE hQ]
    simp only [orthE_orthE, hQ, orthE_one]
  have h2 : ∀ x : Sp, (orthE Q x) i * (orthE Q x) j * ρ (pt3 x t)
      = ∑ k, ∑ l, Q i k * Q j l * (x k * x l * ρ (pt3 x t)) := by
    intro x; simp [orthE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hint : ∀ k l : Fin 3, Integrable fun x : Sp => Q i k * Q j l * (x k * x l * ρ (pt3 x t)) :=
    fun k l => (integrable_wR hρ ((continuous_coord k).mul (continuous_coord l)) hz t).const_mul _
  rw [Matrix.of_apply, h1]
  simp_rw [h2]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hint k l)),
    Finset.sum_congr rfl (fun k _ => integral_finsetSum _ (fun l _ => hint k l))]
  simp_rw [integral_const_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Jm]
  ring


/-! ## The scalar S of (28) -/

theorem sym3_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) :
    A = !![A 0 0, A 0 1, A 0 2; A 0 1, A 1 1, A 1 2; A 0 2, A 1 2, A 2 2] := by
  have h10 : A 1 0 = A 0 1 := by simpa using congrFun (congrFun hA 0) 1
  have h20 : A 2 0 = A 0 2 := by simpa using congrFun (congrFun hA 0) 2
  have h21 : A 2 1 = A 1 2 := by simpa using congrFun (congrFun hA 1) 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h20, h21]

/-- S through the matrix invariants tr A, α·Aα, tr AAᵀ and |Aα|². -/
theorem S28_mat (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) :
    S28 A α = -(1 / 4) * A.trace ^ 2 + 1 / 2 * A.trace * (α ⬝ᵥ (A *ᵥ α)) + 1 / 4 * (α ⬝ᵥ (A *ᵥ α)) ^ 2
      + 1 / 2 * (A * Aᵀ).trace - (A *ᵥ α) ⬝ᵥ (A *ᵥ α) := by
  simp [S28, Matrix.trace, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem ext20_mat (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) :
    ext20 A α = (A * Aᵀ).trace - 2 * ((A *ᵥ α) ⬝ᵥ (A *ᵥ α)) + (α ⬝ᵥ (A *ᵥ α)) ^ 2 := by
  simp [ext20, Matrix.trace, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem trace_conj {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (Q * X * Qᵀ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

theorem conj_mulVec {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (α : Fin 3 → ℝ) : (Q * A * Qᵀ) *ᵥ (Q *ᵥ α) = Q *ᵥ (A *ᵥ α) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one, ← Matrix.mulVec_mulVec]

theorem conj_gram {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (Q * A * Qᵀ) * (Q * A * Qᵀ)ᵀ = Q * (A * Aᵀ) * Qᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]

theorem S28_conj {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (α : Fin 3 → ℝ) : S28 (Q * A * Qᵀ) (Q *ᵥ α) = S28 A α := by
  rw [S28_mat, S28_mat, conj_mulVec hQ, conj_gram hQ, trace_conj hQ, trace_conj hQ, dot_Q hQ, dot_Q hQ]

theorem ext20_conj {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (α : Fin 3 → ℝ) : ext20 (Q * A * Qᵀ) (Q *ᵥ α) = ext20 A α := by
  rw [ext20_mat, ext20_mat, conj_mulVec hQ, conj_gram hQ, trace_conj hQ, dot_Q hQ, dot_Q hQ]

/-- ½ Σ (PAP − ½ tr(PAP) P)² for symmetric A and any α, with n = Σ α_i². -/
theorem ttA_sq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) (α : Fin 3 → ℝ) :
    1 / 2 * ∑ μ, ∑ ν, ttA A α μ ν ^ 2
      = -(1 / 8) * (∑ μ, A μ μ) ^ 2 + (∑ μ, A μ μ) * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ)
        + 1 / 2 * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) ^ 2 + 1 / 2 * ∑ μ, ∑ ν, A μ ν ^ 2
        - 2 * ∑ μ, ∑ σ, ∑ τ, A μ σ * A μ τ * α σ * α τ
        + (∑ i, α i ^ 2) * (-(1 / 4) * (∑ μ, A μ μ) ^ 2 - 1 / 4 * (∑ μ, A μ μ) * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ)
          + ∑ μ, ∑ σ, ∑ τ, A μ σ * A μ τ * α σ * α τ)
        + (∑ i, α i ^ 2) ^ 2 * (1 / 8 * (∑ μ, A μ μ) ^ 2 - 1 / 2 * (∑ μ, A μ μ) * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ)
          - 1 / 8 * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) ^ 2)
        + (∑ i, α i ^ 2) ^ 3 * (1 / 4 * (∑ μ, A μ μ) * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ)
          - 1 / 4 * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) ^ 2)
        + (∑ i, α i ^ 2) ^ 4 * (1 / 8 * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) ^ 2) := by
  rw [sym3_eq hA]
  simp [ttA, Matrix.mul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.trace, Fin.sum_univ_three]
  ring

theorem S28_e1 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) : S28 A ![1, 0, 0] = brk27 A := by
  rw [sym3_eq hA]
  simp [S28, brk27, Fin.sum_univ_three]
  ring

theorem ext20_e1 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) :
    ext20 A ![1, 0, 0] = A 1 1 ^ 2 + 2 * A 1 2 ^ 2 + A 2 2 ^ 2 := by
  rw [sym3_eq hA]
  simp [ext20, Fin.sum_univ_three]
  ring

theorem S28_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) : S28 (c • A) α = c ^ 2 * S28 A α := by
  simp only [S28, Matrix.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three]
  ring

theorem transpose_smul_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) (c : ℝ) : (c • A)ᵀ = c • A := by
  rw [Matrix.transpose_smul, hA]

theorem conj_symm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    (Q * A * Qᵀ)ᵀ = Q * A * Qᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]

/-- The five test arrays of the uniqueness statements. -/
theorem symm_test {A : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i j, A j i = A i j) : Aᵀ = A := by
  ext i j; exact h i j

theorem uniq28 (c : Fin 5 → ℝ) (tgt : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (h : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A → ∑ k, c k * inv28 A ![1, 0, 0] k = tgt A) :
    c 0 + c 1 + c 2 + c 3 + c 4 = tgt !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    ∧ c 0 + c 3 = tgt !![0, 0, 0; 0, 1, 0; 0, 0, 0]
    ∧ 4 * c 0 + 2 * c 3 = tgt !![0, 0, 0; 0, 1, 0; 0, 0, 1]
    ∧ 2 * c 3 + c 4 = tgt !![0, 1, 0; 1, 0, 0; 0, 0, 0]
    ∧ 4 * c 0 + 2 * c 1 + c 2 + 2 * c 3 + c 4 = tgt !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
  have t : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, A j i = A i j) → ∑ k, c k * inv28 A ![1, 0, 0] k = tgt A :=
    fun A hA => h A (symm_test hA)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← t _ (by intro i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [inv28, Fin.sum_univ_five, Fin.sum_univ_three]
  · rw [← t _ (by intro i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [inv28, Fin.sum_univ_five, Fin.sum_univ_three]
  · rw [← t _ (by intro i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [inv28, Fin.sum_univ_five, Fin.sum_univ_three]; ring
  · rw [← t _ (by intro i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [inv28, Fin.sum_univ_five, Fin.sum_univ_three]; ring
  · rw [← t _ (by intro i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [inv28, Fin.sum_univ_five, Fin.sum_univ_three]; ring

theorem S28_inv (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) :
    S28 A α = ∑ k, ![-(1 / 4), 1 / 2, 1 / 4, 1 / 2, -1] k * inv28 A α k := by
  simp [S28, inv28, Fin.sum_univ_five]; ring

theorem ext20_inv (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) :
    ext20 A α = ∑ k, ![0, 0, 1, 1, -2] k * inv28 A α k := by
  simp [ext20, inv28, Fin.sum_univ_five]; ring

theorem eq28 : Eq28 := by
  refine ⟨?_, S28_inv, ?_, fun A Q α hQ => S28_conj hQ A α, ?_⟩
  · intro A hA
    refine ⟨(S28_e1 hA).trans rfl, ?_, ?_⟩
    · simp [Fin.sum_univ_three]
    · rw [sym3_eq hA]; simp [Fin.sum_univ_three]; ring
  · intro c
    constructor
    · intro h
      obtain ⟨e1, e2, e3, e4, e5⟩ := uniq28 c _ h
      simp at e1 e2 e3 e4 e5
      funext k; fin_cases k <;> simp <;> linarith
    · rintro rfl A hA
      rw [← S28_inv, S28_e1 hA, brk27]
  · intro A α hA hα
    have h := ttA_sq hA α
    rw [hα] at h
    have hS : S28 A α = 1 / 2 * ∑ μ, ∑ ν, ttA A α μ ν ^ 2 := by
      rw [h, S28]; ring
    refine ⟨hS, ?_⟩
    rw [hS]; positivity


/-! ## (29): the frame whose x₁-axis is α -/

/-- For unit α there is an orthogonal Q with Qα = (1, 0, 0): Q = 1 if α = (1, 0, 0), otherwise the reflection in
the plane normal to α − (1, 0, 0), with w = 1/(1 − α₁). -/
theorem exists_frame (α : Fin 3 → ℝ) (hα : ∑ i, α i ^ 2 = 1) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 ∧ Q *ᵥ α = ![1, 0, 0] := by
  simp only [Fin.sum_univ_three] at hα
  by_cases h0 : α 0 = 1
  · have h1 : α 1 = 0 := by nlinarith
    have h2 : α 2 = 0 := by nlinarith
    refine ⟨1, by simp, ?_⟩
    rw [Matrix.one_mulVec]
    funext i; fin_cases i <;> simp [h0, h1, h2]
  · set w := 1 / (1 - α 0)
    have hw : w * (1 - α 0) = 1 := by
      simp only [w]; field_simp [sub_ne_zero.2 (Ne.symm h0)]
    refine ⟨!![α 0, α 1, α 2; α 1, 1 - w * α 1 ^ 2, -(w * α 1 * α 2); α 2, -(w * α 1 * α 2), 1 - w * α 2 ^ 2],
      ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
      · linear_combination hα
      · linear_combination (-w * α 1) * hα + (-(α 1 * (α 0 + 1))) * hw
      · linear_combination (-w * α 2) * hα + (-(α 2 * (α 0 + 1))) * hw
      · linear_combination (-w * α 1) * hα + (-(α 1 * (α 0 + 1))) * hw
      · linear_combination (-w ^ 2 * α 0 ^ 2 + w ^ 2 * α 1 ^ 2 + w ^ 2 - 2 * w + 1) * hα
          + (-(α 0 ^ 2 + α 2 ^ 2 - 1) * (w * α 0 + w - 1)) * hw
      · linear_combination (w ^ 2 * α 1 * α 2) * hα + (α 1 * α 2 * (w * α 0 + w - 1)) * hw
      · linear_combination (-w * α 2) * hα + (-(α 2 * (α 0 + 1))) * hw
      · linear_combination (w ^ 2 * α 1 * α 2) * hα + (α 1 * α 2 * (w * α 0 + w - 1)) * hw
      · linear_combination (w ^ 2 * α 2 ^ 2) * hα + (α 2 ^ 2 * (w * α 0 + w - 1)) * hw
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · linear_combination hα
      · linear_combination (-w * α 1) * hα + (-(α 1 * (α 0 + 1))) * hw
      · linear_combination (-w * α 2) * hα + (-(α 2 * (α 0 + 1))) * hw

/-- y ↦ (Qᵀ y_space, y_time) as a continuous linear map of space-time. -/
noncomputable def Lq (Q : Matrix (Fin 3) (Fin 3) ℝ) : Pt →L[ℝ] Pt :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => pt3 (orthE Qᵀ (sp3 y)) (y 3)
      map_add' := fun y z => by
        funext i; fin_cases i <;> simp [pt3, orthE, sp3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      map_smul' := fun c y => by
        funext i; fin_cases i <;> simp [pt3, orthE, sp3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring }

theorem Lq_apply (Q : Matrix (Fin 3) (Fin 3) ℝ) (y : Pt) : Lq Q y = pt3 (orthE Qᵀ (sp3 y)) (y 3) := rfl

theorem Lq_single (Q : Matrix (Fin 3) (Fin 3) ℝ) : Lq Q (Pi.single 3 1) = Pi.single 3 1 := by
  funext i; fin_cases i <;> simp [Lq_apply, pt3, orthE, sp3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem turn_eq (Q : Matrix (Fin 3) (Fin 3) ℝ) (ρ : Pt → ℝ) : turn Q ρ = ρ ∘ Lq Q := rfl

theorem dtE_turn (Q : Matrix (Fin 3) (Fin 3) ℝ) {ρ : Pt → ℝ} (hρ : Differentiable ℝ ρ) :
    dtE (turn Q ρ) = turn Q (dtE ρ) := by
  funext y
  have h : HasFDerivAt (turn Q ρ) ((fderiv ℝ ρ (Lq Q y)).comp (Lq Q)) y :=
    (hρ _).hasFDerivAt.comp y (Lq Q).hasFDerivAt
  rw [dtE, h.fderiv, ContinuousLinearMap.comp_apply, Lq_single]
  rfl

theorem contDiff_turn (Q : Matrix (Fin 3) (Fin 3) ℝ) {ρ : Pt → ℝ} {n : ℕ∞} (hρ : ContDiff ℝ n ρ) :
    ContDiff ℝ n (turn Q ρ) := hρ.comp (Lq Q).contDiff

theorem turn_far {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) {ρ : Pt → ℝ} {a : ℝ}
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) :
    ∀ (x : Sp) (s : ℝ), a < ‖x‖ → turn Q ρ (pt3 x s) = 0 := fun x s hx => by
  rw [turn_pt3]; exact hz _ _ (by rwa [norm_orthE (tQ_orth hQ)])

theorem J3_turn {ρ : Pt → ℝ} {a : ℝ} (hρ : ContDiff ℝ 3 ρ) (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (t : ℝ) : J3 (turn Q ρ) t = Q * J3 ρ t * Qᵀ := by
  have h1 : ContDiff ℝ 2 (dtE ρ) := contDiff_dtE (n := 2) hρ
  have h2 : ContDiff ℝ 1 (dtE (dtE ρ)) := contDiff_dtE (n := 1) h1
  have h3 : ContDiff ℝ 0 (dtE (dtE (dtE ρ))) := contDiff_dtE (n := 0) h2
  rw [J3_eq (contDiff_turn Q hρ) (turn_far hQ hz), J3_eq hρ hz,
    dtE_turn Q (hρ.differentiable (by norm_num)), dtE_turn Q (h1.differentiable (by norm_num)),
    dtE_turn Q (h2.differentiable (by norm_num))]
  exact Jm_turn (contDiff_zero.1 h3) (dtE_far (dtE_far (dtE_far hz))) hQ t

theorem Jm_symm (ρ : Pt → ℝ) (i j : Fin 3) (t : ℝ) : Jm ρ j i t = Jm ρ i j t := by
  simp only [Jm]; congr 1; funext x; ring

theorem J3_symm (ρ : Pt → ℝ) (t : ℝ) : (J3 ρ t)ᵀ = J3 ρ t := by
  ext i j
  simp only [Matrix.transpose_apply, J3, Matrix.of_apply]
  rw [show Jm ρ j i = Jm ρ i j from funext fun s => Jm_symm ρ i j s]

theorem sqrt_div_sq {u : ℝ} (hu : 0 ≤ u) (R : ℝ) :
    (Real.sqrt u / (8 * Real.pi * R)) ^ 2 = u / (64 * Real.pi ^ 2 * R ^ 2) := by
  rw [div_pow, Real.sq_sqrt hu]; ring

theorem S28_frame {A Q : Matrix (Fin 3) (Fin 3) ℝ} {α : Fin 3 → ℝ} (hA : Aᵀ = A) (hQ : Qᵀ * Q = 1)
    (hα : Q *ᵥ α = ![1, 0, 0]) : S28 A α = brk27 (Q * A * Qᵀ) := by
  rw [← S28_conj hQ A α, hα, S28_e1 (conj_symm hA Q)]

theorem mulVec_QQt {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (v : Fin 3 → ℝ) : Q *ᵥ (Qᵀ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, mul_tQ hQ, Matrix.one_mulVec]

theorem eq29 : Eq29 := by
  refine ⟨?_, exists_frame, fun A Q α hA hQ hα => S28_frame hA hQ hα, ?_, ?_⟩
  · intro κ R K hκ hK
    rw [S28_smul, S28_smul, S28_e1 hK, sqrt_div_sq hκ, sqrt_div_sq (by linarith)]
    constructor <;> ring
  · intro ρ a t Q hρ hz hQ
    exact Jm_turn hρ hz hQ t
  · intro ρ a t κ R Q hρ hz hQ hκ
    refine ⟨J3_turn hρ hz hQ t, ?_⟩
    rw [S28_smul, S28_frame (J3_symm ρ t) hQ (mulVec_QQt hQ _), ← J3_turn hρ hz hQ t,
      sqrt_div_sq (by linarith)]
    ring


/-! ## The mean over all directions -/

attribute [fun_prop] continuous_coord

theorem vol_ball_pos : 0 < (volume (Metric.ball (0 : Sp) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

theorem dmean_const (c : ℝ) : dmean (fun _ => c) = c := by
  rw [dmean, setIntegral_const, measureReal_def, smul_eq_mul]
  field_simp [vol_ball_pos.ne']

theorem norm_dir_le (x : Sp) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  by_cases hx : x = 0
  · simp [hx]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem norm_dir (x : Sp) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem intOn_dir {f : Sp → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x : Sp => f (‖x‖⁻¹ • x)) (Metric.ball (0 : Sp) 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Sp) 1).exists_bound_of_continuousOn hf.continuousOn
  have hm : Measurable fun x : Sp => f (‖x‖⁻¹ • x) := hf.measurable.comp (measurable_norm.inv.smul measurable_id)
  exact Measure.integrableOn_of_bounded measure_ball_lt_top.ne hm.aestronglyMeasurable
    (Eventually.of_forall fun x => hC _ (by simpa using norm_dir_le x))

theorem dmean_add {f g : Sp → ℝ} (hf : Continuous f) (hg : Continuous g) :
    dmean (fun α => f α + g α) = dmean f + dmean g := by
  simp only [dmean]
  rw [integral_add (intOn_dir hf) (intOn_dir hg), add_div]

theorem dmean_sum {ι : Type*} (s : Finset ι) {f : ι → Sp → ℝ} (hf : ∀ i, Continuous (f i)) :
    dmean (fun α => ∑ i ∈ s, f i α) = ∑ i ∈ s, dmean (f i) := by
  simp only [dmean]
  rw [integral_finsetSum s (fun i _ => intOn_dir (hf i)), Finset.sum_div]

theorem dmean_mul (c : ℝ) (f : Sp → ℝ) : dmean (fun α => c * f α) = c * dmean f := by
  simp only [dmean]; rw [integral_const_mul, mul_div_assoc]

theorem dmean_neg (f : Sp → ℝ) : dmean (fun α => -f α) = -dmean f := by
  simp only [dmean]; rw [integral_neg, neg_div]

theorem dmean_orthE (f : Sp → ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) :
    dmean (fun α => f (orthE Q α)) = dmean f := by
  simp only [dmean]
  congr 1
  set e := oE Q hQ
  have h1 : ∀ x : Sp, f (orthE Q (‖x‖⁻¹ • x)) = (fun y : Sp => f (‖y‖⁻¹ • y)) (e x) := by
    intro x
    simp only [e, ← oE_apply Q hQ, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.norm_map]
  have h2 : e ⁻¹' Metric.ball (0 : Sp) 1 = Metric.ball (0 : Sp) 1 := by
    ext x; simp [e]
  simp_rw [h1]
  have h3 := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y : Sp => f (‖y‖⁻¹ • y)) (Metric.ball 0 1)
  rw [h2] at h3
  exact h3

theorem dmean_sphere {f g : Sp → ℝ} (h : ∀ α : Sp, ‖α‖ = 1 → f α = g α) : dmean f = dmean g := by
  simp only [dmean]
  congr 1
  have h0 : ∀ᵐ x ∂(volume : Measure Sp), x ≠ 0 := by
    rw [ae_iff]; simp
  exact setIntegral_congr_ae measurableSet_ball (h0.mono fun x hx _ => h _ (norm_dir x hx))


theorem dmean_sub {f g : Sp → ℝ} (hf : Continuous f) (hg : Continuous g) :
    dmean (fun α => f α - g α) = dmean f - dmean g := by
  simp only [dmean]
  rw [integral_sub (intOn_dir hf) (intOn_dir hg), sub_div]

theorem sphere_sum (α : Sp) (h : ‖α‖ = 1) : α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 = 1 := by
  have h2 : ‖α‖ ^ 2 = α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_three]
  rw [h] at h2; linarith

/-- The reflection x_k ↦ −x_k. -/
noncomputable def Fl (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i => if i = k then -1 else 1

theorem Fl_orth (k : Fin 3) : (Fl k)ᵀ * Fl k = 1 := by
  rw [Fl, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; split_ifs <;> norm_num

theorem orthE_coord (Q : Matrix (Fin 3) (Fin 3) ℝ) (α : Sp) (i : Fin 3) :
    orthE Q α i = Q i 0 * α 0 + Q i 1 * α 1 + Q i 2 * α 2 := by
  simp [orthE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem dmean_odd (k : Fin 3) (f : Sp → ℝ) (h : ∀ α, f (orthE (Fl k) α) = -f α) : dmean f = 0 := by
  have h1 := dmean_orthE f (Fl_orth k)
  simp_rw [h] at h1
  rw [dmean_neg] at h1
  linarith

/-- Two exchanges of axes and a rotation by the angle with cosine 3/5 about the third axis. -/
noncomputable def S01 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
noncomputable def S02 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
noncomputable def S12 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
noncomputable def R345 : Matrix (Fin 3) (Fin 3) ℝ := !![3 / 5, -(4 / 5), 0; 4 / 5, 3 / 5, 0; 0, 0, 1]

theorem S01_orth : S01ᵀ * S01 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S01, Matrix.mul_apply, Fin.sum_univ_three]
theorem S02_orth : S02ᵀ * S02 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S02, Matrix.mul_apply, Fin.sum_univ_three]
theorem S12_orth : S12ᵀ * S12 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S12, Matrix.mul_apply, Fin.sum_univ_three]
theorem R345_orth : R345ᵀ * R345 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R345, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem dmean_via {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) {f g : Sp → ℝ} (h : ∀ α, f (orthE Q α) = g α) :
    dmean g = dmean f := by
  rw [← dmean_orthE f hQ]; congr 1; funext α; exact (h α).symm

theorem m2_diag : dmean (fun α : Sp => α 0 * α 0) = 1 / 3 ∧ dmean (fun α : Sp => α 1 * α 1) = 1 / 3
    ∧ dmean (fun α : Sp => α 2 * α 2) = 1 / 3 := by
  have e1 : dmean (fun α : Sp => α 1 * α 1) = dmean (fun α : Sp => α 0 * α 0) :=
    dmean_via S01_orth (fun α => by simp [orthE_coord, S01])
  have e2 : dmean (fun α : Sp => α 2 * α 2) = dmean (fun α : Sp => α 0 * α 0) :=
    dmean_via S02_orth (fun α => by simp [orthE_coord, S02])
  have hs : dmean (fun α : Sp => α 0 * α 0 + α 1 * α 1 + α 2 * α 2) = 1 := by
    rw [dmean_sphere (g := fun _ => 1) (fun α hα => by rw [← sphere_sum α hα]; ring), dmean_const]
  rw [dmean_add (by fun_prop) (by fun_prop), dmean_add (by fun_prop) (by fun_prop), e1, e2] at hs
  refine ⟨by linarith, by linarith, by linarith⟩

theorem orthE_Fl (k : Fin 3) (α : Sp) (i : Fin 3) : orthE (Fl k) α i = if i = k then -α i else α i := by
  fin_cases k <;> fin_cases i <;> simp [orthE_coord, Fl]

theorem M2 (i j : Fin 3) : dmean (fun α : Sp => α i * α j) = if i = j then 1 / 3 else 0 := by
  obtain ⟨d0, d1, d2⟩ := m2_diag
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]; fin_cases i
    exacts [d0, d1, d2]
  · rw [ite_eq_right_iff.2 (fun h => absurd h hij)]
    exact dmean_odd i _ (fun α => by simp [orthE_Fl, Ne.symm hij])

theorem m4_base : dmean (fun α : Sp => α 0 ^ 4) = 1 / 5 ∧ dmean (fun α : Sp => α 0 ^ 2 * α 1 ^ 2) = 1 / 15 := by
  set a4 := dmean (fun α : Sp => α 0 ^ 4)
  set b := dmean (fun α : Sp => α 0 ^ 2 * α 1 ^ 2)
  have e1 : dmean (fun α : Sp => α 1 ^ 4) = a4 := dmean_via S01_orth (fun α => by simp [orthE_coord, S01])
  have e2 : dmean (fun α : Sp => α 2 ^ 4) = a4 := dmean_via S02_orth (fun α => by simp [orthE_coord, S02])
  have f02 : dmean (fun α : Sp => α 0 ^ 2 * α 2 ^ 2) = b := dmean_via S12_orth (fun α => by simp [orthE_coord, S12])
  have f12 : dmean (fun α : Sp => α 1 ^ 2 * α 2 ^ 2) = b :=
    dmean_via S02_orth (fun α => by simp [orthE_coord, S02]; ring)
  have hs : dmean (fun α : Sp => α 0 ^ 4 + α 1 ^ 4 + α 2 ^ 4 + 2 * (α 0 ^ 2 * α 1 ^ 2) + 2 * (α 0 ^ 2 * α 2 ^ 2)
      + 2 * (α 1 ^ 2 * α 2 ^ 2)) = 1 := by
    rw [dmean_sphere (g := fun _ => 1) (fun α hα => by
      linear_combination (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 + 1) * sphere_sum α hα), dmean_const]
  simp (disch := fun_prop) only [dmean_add, dmean_mul] at hs
  rw [e1, e2, f02, f12] at hs
  have o1 : dmean (fun α : Sp => α 0 ^ 3 * α 1) = 0 := dmean_odd 1 _ (fun α => by simp [orthE_coord, Fl])
  have o2 : dmean (fun α : Sp => α 0 * α 1 ^ 3) = 0 := dmean_odd 1 _ (fun α => by simp [orthE_coord, Fl]; ring)
  have hr : a4 = dmean (fun α : Sp => 81 / 625 * α 0 ^ 4 + (-(432 / 625)) * (α 0 ^ 3 * α 1)
      + 864 / 625 * (α 0 ^ 2 * α 1 ^ 2) + (-(768 / 625)) * (α 0 * α 1 ^ 3) + 256 / 625 * α 1 ^ 4) :=
    (dmean_via R345_orth (fun α => by simp [orthE_coord, R345]; ring)).symm
  simp (disch := fun_prop) only [dmean_add, dmean_mul] at hr
  rw [o1, o2, e1] at hr
  constructor <;> linarith


theorem m4_val (a : Fin 3) : dmean (fun α : Sp => α a ^ 4) = 1 / 5 := by
  have h0 := m4_base.1
  fin_cases a
  · exact h0
  · rw [← h0]; exact dmean_via S01_orth (fun α => by simp [orthE_coord, S01])
  · rw [← h0]; exact dmean_via S02_orth (fun α => by simp [orthE_coord, S02])

theorem m22_val (a b : Fin 3) (hab : a ≠ b) : dmean (fun α : Sp => α a ^ 2 * α b ^ 2) = 1 / 15 := by
  have h0 := m4_base.2
  fin_cases a <;> fin_cases b <;> simp at hab
  · exact h0
  · rw [← h0]; exact dmean_via S12_orth (fun α => by simp [orthE_coord, S12])
  · rw [← h0]; exact dmean_via S01_orth (fun α => by simp [orthE_coord, S01])
  · rw [← h0]; exact dmean_via S02_orth (fun α => by simp [orthE_coord, S02]; try ring)
  · rw [← h0]; exact dmean_via S12_orth (fun α => by simp [orthE_coord, S12]; try ring)
  · rw [← h0]; exact dmean_via S02_orth (fun α => by simp [orthE_coord, S02])

theorem dval4 (a : Fin 3) (f : Sp → ℝ) (h : ∀ α, f α = α a ^ 4) (v : ℝ) (hv : v = 1 / 5) : dmean f = v := by
  rw [show f = fun α : Sp => α a ^ 4 from funext h, m4_val, hv]

theorem dval22 (a b : Fin 3) (hab : a ≠ b) (f : Sp → ℝ) (h : ∀ α, f α = α a ^ 2 * α b ^ 2) (v : ℝ)
    (hv : v = 1 / 15) : dmean f = v := by
  rw [show f = fun α : Sp => α a ^ 2 * α b ^ 2 from funext h, m22_val a b hab, hv]

theorem dval0 (k : Fin 3) (f : Sp → ℝ) (h : ∀ α, f (orthE (Fl k) α) = -f α) (v : ℝ) (hv : v = 0) : dmean f = v := by
  rw [dmean_odd k f h, hv]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The fourth moments over all directions: (δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk)/15. The `done`s keep each
alternative fail-closed, so the two linters are off for this proof only. -/
theorem M4 (i j k l : Fin 3) : dmean (fun α : Sp => α i * α j * α k * α l)
    = ((if i = j then 1 else 0) * (if k = l then 1 else 0) + (if i = k then 1 else 0) * (if j = l then 1 else 0)
       + (if i = l then 1 else 0) * (if j = k then 1 else 0)) / 15 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;>
    first
    | (refine dval4 0 _ (fun α => ?_) _ ?_; ring1; norm_num; done)
    | (refine dval4 1 _ (fun α => ?_) _ ?_; ring1; norm_num; done)
    | (refine dval4 2 _ (fun α => ?_) _ ?_; ring1; norm_num; done)
    | (refine dval22 0 1 (by decide) _ (fun α => ?_) _ ?_; ring1; norm_num; done)
    | (refine dval22 0 2 (by decide) _ (fun α => ?_) _ ?_; ring1; norm_num; done)
    | (refine dval22 1 2 (by decide) _ (fun α => ?_) _ ?_; ring1; norm_num; done)
    | (refine dval0 0 _ (fun α => ?_) _ ?_; (simp [orthE_Fl] <;> ring1); simp; done)
    | (refine dval0 1 _ (fun α => ?_) _ ?_; (simp [orthE_Fl] <;> ring1); simp; done)

theorem sym_entries {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) : A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 :=
  ⟨by simpa using congrFun (congrFun hA 0) 1, by simpa using congrFun (congrFun hA 0) 2,
    by simpa using congrFun (congrFun hA 1) 2⟩

theorem mean_q (A : Matrix (Fin 3) (Fin 3) ℝ) :
    dmean (fun α : Sp => ∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) = (∑ μ, A μ μ) / 3 := by
  have h : (fun α : Sp => ∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) = fun α => ∑ ϱ, ∑ σ, A ϱ σ * (α ϱ * α σ) := by
    funext α; simp only [mul_assoc]
  rw [h]
  simp (disch := fun_prop) only [dmean_sum, dmean_mul, M2]
  simp [Fin.sum_univ_three]; ring

theorem mean_r (A : Matrix (Fin 3) (Fin 3) ℝ) :
    dmean (fun α : Sp => ∑ μ, ∑ σ, ∑ τ, A μ σ * A μ τ * α σ * α τ) = (∑ μ, ∑ ν, A μ ν ^ 2) / 3 := by
  have h : (fun α : Sp => ∑ μ, ∑ σ, ∑ τ, A μ σ * A μ τ * α σ * α τ)
      = fun α => ∑ μ, ∑ σ, ∑ τ, A μ σ * A μ τ * (α σ * α τ) := by
    funext α; simp only [mul_assoc]
  rw [h]
  simp (disch := fun_prop) only [dmean_sum, dmean_mul, M2]
  simp [Fin.sum_univ_three]; ring

theorem mean_q2 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) :
    dmean (fun α : Sp => (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) ^ 2)
      = ((∑ μ, A μ μ) ^ 2 + 2 * ∑ μ, ∑ ν, A μ ν ^ 2) / 15 := by
  have h : (fun α : Sp => (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) ^ 2)
      = fun α => ∑ ϱ, ∑ σ, ∑ κ, ∑ l, A ϱ σ * A κ l * (α ϱ * α σ * α κ * α l) := by
    funext α; simp only [Fin.sum_univ_three]; ring
  rw [h]
  simp (disch := fun_prop) only [dmean_sum, dmean_mul, M4]
  obtain ⟨h10, h20, h21⟩ := sym_entries hA
  simp [Fin.sum_univ_three, h10, h20, h21]; ring

theorem continuous_S28 (A : Matrix (Fin 3) (Fin 3) ℝ) : Continuous fun α : Sp => S28 A ⇑α := by
  unfold S28; fun_prop

theorem mean_S28 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) : dmean (fun α : Sp => S28 A ⇑α) = brk30 A / 5 := by
  simp only [S28]
  rw [dmean_sub (by fun_prop) (by fun_prop), dmean_add (by fun_prop) (by fun_prop),
    dmean_add (by fun_prop) (by fun_prop), dmean_add (by fun_prop) (by fun_prop), dmean_const, dmean_const,
    dmean_mul, dmean_mul, mean_q, mean_q2 hA, mean_r, brk30]
  ring

theorem mean_ext20 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) :
    dmean (fun α : Sp => ext20 A ⇑α) = (7 * ∑ μ, ∑ ν, A μ ν ^ 2 + (∑ μ, A μ μ) ^ 2) / 15 := by
  simp only [ext20]
  rw [dmean_add (by fun_prop) (by fun_prop), dmean_sub (by fun_prop) (by fun_prop), dmean_const, dmean_mul,
    mean_r, mean_q2 hA]
  ring

theorem eq30 : Eq30 := by
  refine ⟨⟨dmean_const 1, fun f Q hQ => dmean_orthE f hQ⟩, M2, m4_base.1, m4_base.2, fun A hA => mean_S28 hA, ?_⟩
  intro κ R G K hκ hR hK
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm : ∀ u : ℝ, 0 ≤ u → 4 * Real.pi * R ^ 2 * dmean (fun α : Sp => S28 ((Real.sqrt u / (8 * Real.pi * R)) • K) ⇑α)
      = u / (80 * Real.pi) * brk30 K := by
    intro u hu
    simp only [S28_smul]
    rw [dmean_mul, mean_S28 hK, sqrt_div_sq hu]
    field_simp
    ring
  refine ⟨hm κ hκ, ?_, ?_⟩
  · rw [hm (2 * κ) (by linarith)]; field_simp; ring
  · intro h; subst h; field_simp; ring

/-- A rotation by π about the first axis, one about the third, and the cyclic exchange of the axes. -/
noncomputable def D1 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
noncomputable def D3 : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
noncomputable def Pc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

theorem D1_rot : D1ᵀ * D1 = 1 ∧ D1.det = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [D1, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [D1, Matrix.det_fin_three]
theorem D3_rot : D3ᵀ * D3 = 1 ∧ D3.det = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [D3, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [D3, Matrix.det_fin_three]
theorem Pc_rot : Pcᵀ * Pc = 1 ∧ Pc.det = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Pc, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Pc, Matrix.det_fin_three]

/-- An array fixed by D1, D3 and Pc is a multiple of δ. -/
theorem fixed_scalar (J : Matrix (Fin 3) (Fin 3) ℝ) (h1 : J = D1 * J * D1ᵀ) (h3 : J = D3 * J * D3ᵀ)
    (hp : J = Pc * J * Pcᵀ) : ∀ i j : Fin 3, J i j = if i = j then J 0 0 else 0 := by
  have e := fun (Q : Matrix (Fin 3) (Fin 3) ℝ) (h : J = Q * J * Qᵀ) (i j : Fin 3) => congrFun (congrFun h i) j
  have a01 := e _ h1 0 1; have a02 := e _ h1 0 2; have a10 := e _ h1 1 0; have a20 := e _ h1 2 0
  have a12 := e _ h3 1 2; have a21 := e _ h3 2 1
  have p0 := e _ hp 0 0; have p1 := e _ hp 1 1
  simp [D1, D3, Pc, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at a01 a02 a10 a20 a12 a21 p0 p1
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem Jm_inv {ρ : Pt → ℝ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hinv : ∀ (x : Sp) (s : ℝ), ρ (pt3 (orthE Qᵀ x) s) = ρ (pt3 x s)) (i j : Fin 3) (t : ℝ) :
    Jm (turn Q ρ) i j t = Jm ρ i j t := by
  simp only [Jm, turn_pt3, hinv]

theorem sphere_J {ρ : Pt → ℝ} {a : ℝ} (hρ : Continuous ρ) (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0)
    (hinv : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 → Q.det = 1 → ∀ (x : Sp) (s : ℝ),
      ρ (pt3 (orthE Q x) s) = ρ (pt3 x s)) (t : ℝ) :
    ∀ i j : Fin 3, Jm ρ i j t = if i = j then Jm ρ 0 0 t else 0 := by
  have key : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 → Q.det = 1 →
      Matrix.of (fun i j => Jm ρ i j t) = Q * Matrix.of (fun i j => Jm ρ i j t) * Qᵀ := by
    intro Q hQ hd
    rw [← Jm_turn hρ hz hQ t]
    ext i j
    simp only [Matrix.of_apply]
    exact (Jm_inv (hinv Qᵀ (tQ_orth hQ) (by rw [Matrix.det_transpose, hd])) i j t).symm
  have h := fixed_scalar _ (key D1 D1_rot.1 D1_rot.2) (key D3 D3_rot.1 D3_rot.2) (key Pc Pc_rot.1 Pc_rot.2)
  intro i j
  simpa using h i j

theorem dtE_inv {ρ : Pt → ℝ} (hρ : ContDiff ℝ 1 ρ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hinv : ∀ (x : Sp) (s : ℝ), ρ (pt3 (orthE Q x) s) = ρ (pt3 x s)) :
    ∀ (x : Sp) (s : ℝ), dtE ρ (pt3 (orthE Q x) s) = dtE ρ (pt3 x s) := by
  intro x s
  have h1 := hasDerivAt_slice hρ (orthE Q x) s
  have h2 := hasDerivAt_slice hρ x s
  have he : (fun r => ρ (pt3 (orthE Q x) r)) = fun r => ρ (pt3 x r) := funext fun r => hinv x r
  rw [he] at h1
  exact h1.unique h2

theorem S28_one (α : Fin 3 → ℝ) (hα : ∑ i, α i ^ 2 = 1) (c : ℝ) : S28 (c • 1) α = 0 := by
  rw [S28_smul]
  simp only [Fin.sum_univ_three] at hα
  have : S28 1 α = 0 := by
    simp [S28, Matrix.one_apply, Fin.sum_univ_three]
    linear_combination (1 / 4 * (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 + 3)) * hα
  rw [this, mul_zero]

theorem brk30_eq {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : Kᵀ = K) :
    brk30 K = 2 * (K 0 1 ^ 2 + K 0 2 ^ 2 + K 1 2 ^ 2)
      + ((K 0 0 - K 1 1) ^ 2 + (K 0 0 - K 2 2) ^ 2 + (K 1 1 - K 2 2) ^ 2) / 3 := by
  obtain ⟨h10, h20, h21⟩ := sym_entries hK
  simp [brk30, Fin.sum_univ_three, h10, h20, h21]; ring

theorem brk30_iff {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : Kᵀ = K) :
    0 ≤ brk30 K ∧ (brk30 K = 0 ↔ ∃ j : ℝ, K = j • 1) := by
  rw [brk30_eq hK]
  refine ⟨by positivity, ?_, ?_⟩
  · intro h
    have s1 := sq_nonneg (K 0 1); have s2 := sq_nonneg (K 0 2); have s3 := sq_nonneg (K 1 2)
    have s4 := sq_nonneg (K 0 0 - K 1 1); have s5 := sq_nonneg (K 0 0 - K 2 2)
    have s6 := sq_nonneg (K 1 1 - K 2 2)
    have e1 : K 0 1 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 (by linarith)
    have e2 : K 0 2 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 (by linarith)
    have e3 : K 1 2 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 (by linarith)
    have e4 : K 0 0 - K 1 1 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 (by linarith)
    have e5 : K 0 0 - K 2 2 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 (by linarith)
    obtain ⟨h10, h20, h21⟩ := sym_entries hK
    refine ⟨K 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨j, rfl⟩
    simp

theorem eqSphere164 : EqSphere164 := by
  refine ⟨fun ρ a t hρ hz hinv => sphere_J hρ hz hinv t, ?_, fun K hK => brk30_iff hK, ?_⟩
  · intro ρ a t hρ hz hinv
    have h1 : ContDiff ℝ 2 (dtE ρ) := contDiff_dtE (n := 2) hρ
    have h2 : ContDiff ℝ 1 (dtE (dtE ρ)) := contDiff_dtE (n := 1) h1
    have h3 : ContDiff ℝ 0 (dtE (dtE (dtE ρ))) := contDiff_dtE (n := 0) h2
    have hi : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 → Q.det = 1 → ∀ (x : Sp) (s : ℝ),
        dtE (dtE (dtE ρ)) (pt3 (orthE Q x) s) = dtE (dtE (dtE ρ)) (pt3 x s) := fun Q hQ hd =>
      dtE_inv (h2.of_le (by norm_num)) (dtE_inv (h1.of_le (by norm_num))
        (dtE_inv (hρ.of_le (by norm_num)) (hinv Q hQ hd)))
    have hJ := sphere_J (contDiff_zero.1 h3) (dtE_far (dtE_far (dtE_far hz))) hi t
    have hJ3 : J3 ρ t = J3 ρ t 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [J3_eq hρ hz]
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hJ i j]; split_ifs <;> simp
    refine ⟨?_, fun c α hα => ?_⟩
    · rw [hJ3]; simp [brk30, Matrix.one_apply]; ring
    · rw [hJ3, smul_smul]; exact S28_one α hα _
  · intro A hA
    rw [mean_S28 hA]
    linarith [(brk30_iff hA).1]

theorem eqEarlier164 : EqEarlier164 := by
  refine ⟨fun κ g22 g23 g33 y hκ h22 h23 h33 => eqEarlier_i κ g22 g23 g33 y hκ h22 h23 h33,
    fun ρ a κ R hρ hz hκ y => eqEarlier_ii κ R hρ hz hκ y, ?_, ?_, ?_⟩
  · intro κ j hκ hj
    refine ⟨?_, ?_⟩
    · simp [Matrix.one_apply]
      have : 0 < j ^ 2 := by positivity
      positivity
    · simp [brk30, Matrix.one_apply]; ring
  · intro c
    constructor
    · intro h
      obtain ⟨e1, e2, e3, e4, e5⟩ := uniq28 c _ h
      simp at e1 e2 e3 e4 e5
      funext k; fin_cases k <;> simp <;> linarith
    · rintro rfl A hA
      rw [← ext20_inv, ext20_e1 hA]
  · intro A hA
    refine ⟨ext20_inv A, ext20_e1 hA, fun Q α hQ => ext20_conj hQ A α, mean_ext20 hA, ?_⟩
    rw [← (brk30_iff hA).2]
    simp only [brk30]
    constructor <;> intro h <;> linarith

/-! ## The far field (7a) -/

/-- The integrands of (7) and (7a) at a point of the system differ by at most M₀a/(R(R − a)) + M₁a/R. -/
theorem far_pt {F : Pt → ℂ} {a M₀ M₁ R t : ℝ} (hF : ContDiff ℝ 1 F) (h0 : ∀ y, ‖F y‖ ≤ M₀)
    (h1 : ∀ y, ‖pdc F 3 y‖ ≤ M₁) {x x₀ : Sp} (hx : ‖x‖ = R) (hR : a < R) (hx₀ : ‖x₀‖ ≤ a) :
    ‖F (pt3 x₀ (t - ‖x - x₀‖)) / ((‖x - x₀‖ : ℝ) : ℂ) - F (pt3 x₀ (t - R)) / (R : ℂ)‖
      ≤ M₀ * a / (R * (R - a)) + M₁ * a / R := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hx₀
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0)
  have hR0 : 0 < R := by linarith
  have hRa : 0 < R - a := by linarith
  set r := ‖x - x₀‖ with hr_def
  have hrR : |r - R| ≤ a := by
    rw [← hx]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [sub_sub_cancel_left, norm_neg]; exact hx₀)
  have hr : R - a ≤ r := by linarith [(abs_le.1 hrR).1]
  have hr0 : 0 < r := by linarith
  have e1 : |1 / r - 1 / R| ≤ a / (R * (R - a)) := by
    rw [div_sub_div _ _ hr0.ne' hR0.ne', abs_div, abs_of_pos (mul_pos hr0 hR0),
      div_le_div_iff₀ (mul_pos hr0 hR0) (mul_pos hR0 hRa)]
    have h2 : |1 * R - r * 1| ≤ a := by rw [abs_sub_comm]; simpa using hrR
    calc |1 * R - r * 1| * (R * (R - a)) ≤ a * (R * (R - a)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ a * (r * R) := mul_le_mul_of_nonneg_left (by rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hr hR0.le) ha
  have e2 : ‖F (pt3 x₀ (t - r)) - F (pt3 x₀ (t - R))‖ ≤ M₁ * a := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => F (pt3 x₀ s)) (C := M₁)
      (fun s _ => (hasDerivAt_slice hF x₀ s).differentiableAt)
      (fun s _ => by rw [(hasDerivAt_slice hF x₀ s).deriv]; exact h1 _) convex_univ
      (Set.mem_univ (t - R)) (Set.mem_univ (t - r))
    refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (h1 0)))
    rw [Real.norm_eq_abs, show t - r - (t - R) = -(r - R) by ring, abs_neg]
    exact hrR
  have hsplit : F (pt3 x₀ (t - r)) / (r : ℂ) - F (pt3 x₀ (t - R)) / (R : ℂ)
      = F (pt3 x₀ (t - r)) * ((1 / r - 1 / R : ℝ) : ℂ)
        + (F (pt3 x₀ (t - r)) - F (pt3 x₀ (t - R))) * ((1 / R : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (one_div_pos.2 hR0)]
  calc ‖F (pt3 x₀ (t - r))‖ * |1 / r - 1 / R| + ‖F (pt3 x₀ (t - r)) - F (pt3 x₀ (t - R))‖ * (1 / R)
      ≤ M₀ * (a / (R * (R - a))) + M₁ * a * (1 / R) :=
        add_le_add (mul_le_mul (h0 _) e1 (abs_nonneg _) hM₀)
          (mul_le_mul_of_nonneg_right e2 (by positivity))
    _ = M₀ * a / (R * (R - a)) + M₁ * a / R := by ring

/-- A function on space that is continuous on the ball |x| ≤ a and 0 outside it is integrable. -/
theorem integrable_of_far {f : Sp → ℂ} {a : ℝ} (hon : ContinuousOn f (Metric.closedBall 0 a))
    (hf : ∀ x₀ : Sp, a < ‖x₀‖ → f x₀ = 0) : Integrable f := by
  have h := hon.integrableOn_compact (μ := (volume : Measure Sp)) (isCompact_closedBall 0 a)
  rw [← integrable_indicator_iff measurableSet_closedBall] at h
  convert h using 1
  funext x₀
  by_cases hx₀ : x₀ ∈ Metric.closedBall (0 : Sp) a
  · rw [Set.indicator_of_mem hx₀]
  · rw [Set.indicator_of_notMem hx₀, hf x₀ (by simpa using hx₀)]

theorem eqFar162 : EqFar162 := by
  intro κ a M₀ M₁ R t T μ ν x hT hz h0 h1 ha hx hR
  have hR0 : 0 < R := by linarith
  have hFc : Continuous (T μ ν) := hT.continuous
  have hnear : ∀ x₀ ∈ Metric.closedBall (0 : Sp) a, 0 < ‖x - x₀‖ := fun x₀ hx₀ => by
    have h2 : ‖x₀‖ ≤ a := by simpa using hx₀
    linarith [norm_sub_norm_le x x₀]
  have hfi : Integrable fun x₀ : Sp => T μ ν (pt3 x₀ (t - ‖x - x₀‖)) / ((‖x - x₀‖ : ℝ) : ℂ) := by
    refine integrable_of_far (a := a) ?_ (fun x₀ h => by simp [hz x₀ _ h])
    refine ContinuousOn.div (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) fun x₀ hx₀ => ?_
    · exact (continuous_pt3fun hFc).comp
        (continuous_id.prodMk (continuous_const.sub (continuous_const.sub continuous_id).norm))
    · exact Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).norm
    · exact Complex.ofReal_ne_zero.2 (hnear x₀ hx₀).ne'
  have hgi : Integrable fun x₀ : Sp => T μ ν (pt3 x₀ (t - R)) / (R : ℂ) :=
    integrable_of_far (a := a) ((continuous_slice hFc _).div_const _).continuousOn
      (fun x₀ h => by simp [hz x₀ _ h])
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdiff : ret7 κ T μ ν x t - far7a κ T R μ ν t
      = -((κ / (2 * Real.pi) : ℝ) : ℂ) * ∫ x₀ : Sp, (T μ ν (pt3 x₀ (t - ‖x - x₀‖)) / ((‖x - x₀‖ : ℝ) : ℂ)
          - T μ ν (pt3 x₀ (t - R)) / (R : ℂ)) := by
    rw [integral_sub hfi hgi, integral_div]
    simp only [ret7, far7a, vint]
    push_cast
    field_simp
    ring
  rw [hdiff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set K := M₀ * a / (R * (R - a)) + M₁ * a / R
  have hb : ∀ x₀ : Sp, ‖T μ ν (pt3 x₀ (t - ‖x - x₀‖)) / ((‖x - x₀‖ : ℝ) : ℂ) - T μ ν (pt3 x₀ (t - R)) / (R : ℂ)‖
      ≤ (Metric.closedBall (0 : Sp) a).indicator (fun _ => K) x₀ := fun x₀ => by
    by_cases hx₀ : x₀ ∈ Metric.closedBall (0 : Sp) a
    · rw [Set.indicator_of_mem hx₀]
      exact far_pt (hT) h0 h1 hx hR (by simpa using hx₀)
    · have h2 : a < ‖x₀‖ := by simpa using hx₀
      rw [Set.indicator_of_notMem hx₀, hz x₀ _ h2, hz x₀ _ h2]
      simp
  have hKi : Integrable ((Metric.closedBall (0 : Sp) a).indicator fun _ => K) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (continuousOn_const.integrableOn_compact (μ := (volume : Measure Sp)) (isCompact_closedBall 0 a))
  calc _ ≤ ∫ x₀ : Sp, (Metric.closedBall (0 : Sp) a).indicator (fun _ => K) x₀ :=
        norm_integral_le_of_norm_le hKi (Eventually.of_forall hb)
    _ = (volume (Metric.closedBall (0 : Sp) a)).toReal * K := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def]

/-! ## Further lemmas -/

section

open Einstein1915.Nov4 (pd pd2 pd2_comm)

/-! ### A radiating isolated system

From a superpotential Φ(x, t) = t³ φ(x), φ a smooth bump of radius 2: T₁₁ = ∂²Φ/∂t², T₁₄ = T₄₁ = −i ∂²Φ/∂t∂x₁,
T₄₄ = −∂²Φ/∂x₁² = −ρ, every other component 0. Both nonzero rows Σ_ν ∂T_μν/∂x_ν vanish by Schwarz's theorem, so the
hypotheses of `Eq22`–`Eq30` hold, and 𝔍⃛ = diag(12 ∫φ, 0, 0) ≠ 0: the bracket of (30) is positive. -/

/-- y ↦ (y₁, y₂, y₃) as a continuous linear map. -/
noncomputable def S3 : Pt →L[ℝ] Sp :=
  LinearMap.toContinuousLinearMap
    { toFun := sp3
      map_add' := fun y z => PiLp.ext fun i => by fin_cases i <;> simp [sp3]
      map_smul' := fun c y => PiLp.ext fun i => by fin_cases i <;> simp [sp3] }

theorem S3_apply (y : Pt) : S3 y = sp3 y := rfl

theorem S3_single3 : S3 (Pi.single 3 1) = 0 := PiLp.ext fun i => by fin_cases i <;> simp [S3_apply, sp3]

/-- ∂/∂t of g(t) h(x) is g′(t) h(x). -/
theorem pd_time_mul {g : ℝ → ℝ} {h : Sp → ℝ} (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (y : Pt) :
    pd (fun z => g (z 3) * h (sp3 z)) 3 y = deriv g (y 3) * h (sp3 y) := by
  have h1 : HasFDerivAt (fun z : Pt => g (z 3))
      (deriv g (y 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) y :=
    (hg (y 3)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_apply 3 y)
  have h2 : HasFDerivAt (fun z : Pt => h (sp3 z)) ((fderiv ℝ h (sp3 y)).comp S3) y :=
    (hh (sp3 y)).hasFDerivAt.comp y S3.hasFDerivAt
  have h3 : HasFDerivAt (fun z => g (z 3) * h (sp3 z)) _ y := h1.mul h2
  rw [pd, h3.fderiv]
  simp [S3_single3, mul_comm]

theorem contDiff_pd {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (c : Fin 4) : ContDiff ℝ ∞ (pd f c) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem pdc_ofReal {f : Pt → ℝ} {y : Pt} (hf : DifferentiableAt ℝ f y) (c : Fin 4) :
    pdc (fun z => (f z : ℂ)) c y = (pd f c y : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := f y)).comp y hf.hasFDerivAt
  rw [pdc, show (fun z => (f z : ℂ)) = Complex.ofRealCLM ∘ f from rfl, h.fderiv]
  simp [pd]

theorem pd_zero_far {f : Pt → ℝ} {a : ℝ} (hf : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → f (pt3 x s) = 0) (c : Fin 4) :
    ∀ (x : Sp) (s : ℝ), a < ‖x‖ → pd f c (pt3 x s) = 0 := fun x s hx => by
  simp [pd, fderiv_zero_far hf x s hx]

/-- The bump φ: 1 on |x| ≤ 1, 0 on |x| ≥ 2, smooth, with ∫φ > 0. -/
noncomputable def bw : ContDiffBump (0 : Sp) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The superpotential Φ = t³ φ(x). -/
noncomputable def Φw : Pt → ℝ := fun z => z 3 ^ 3 * bw (sp3 z)

/-- ρ = ∂²Φ/∂x₁². -/
noncomputable def ρw : Pt → ℝ := pd (pd Φw 0) 0

/-- T₁₁ = ∂²Φ/∂t², T₁₄ = T₄₁ = −i ∂²Φ/∂t∂x₁, T₄₄ = −ρ, every other component 0. -/
noncomputable def Tw (μ ν : Fin 4) : Pt → ℂ := fun y =>
  !![(pd (pd Φw 3) 3 y : ℂ), 0, 0, -Complex.I * (pd (pd Φw 3) 0 y : ℂ);
     0, 0, 0, 0;
     0, 0, 0, 0;
     -Complex.I * (pd (pd Φw 3) 0 y : ℂ), 0, 0, ((-ρw y : ℝ) : ℂ)] μ ν

theorem contDiff_Φw : ContDiff ℝ ∞ Φw :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).contDiff.pow 3).mul
    (bw.contDiff.comp S3.contDiff)

theorem Φw_far : ∀ (x : Sp) (s : ℝ), 2 < ‖x‖ → Φw (pt3 x s) = 0 := fun x s hx => by
  have : bw x = 0 := bw.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
  simp [Φw, sp3_pt3, this]

theorem cd_A : ContDiff ℝ ∞ (pd (pd Φw 3) 3) := contDiff_pd (contDiff_pd contDiff_Φw 3) 3
theorem cd_B : ContDiff ℝ ∞ (pd (pd Φw 3) 0) := contDiff_pd (contDiff_pd contDiff_Φw 3) 0
theorem cd_ρw : ContDiff ℝ ∞ ρw := contDiff_pd (contDiff_pd contDiff_Φw 0) 0

theorem far_A : ∀ (x : Sp) (s : ℝ), 2 < ‖x‖ → pd (pd Φw 3) 3 (pt3 x s) = 0 :=
  pd_zero_far (pd_zero_far Φw_far 3) 3
theorem far_B : ∀ (x : Sp) (s : ℝ), 2 < ‖x‖ → pd (pd Φw 3) 0 (pt3 x s) = 0 :=
  pd_zero_far (pd_zero_far Φw_far 3) 0
theorem far_ρw : ∀ (x : Sp) (s : ℝ), 2 < ‖x‖ → ρw (pt3 x s) = 0 :=
  pd_zero_far (pd_zero_far Φw_far 0) 0

theorem ofReal_contDiff {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 3 fun y => (f y : ℂ) :=
  contDiff_infty.1 (Complex.ofRealCLM.contDiff.comp hf) 3

theorem isoSys_Tw : isoSys Tw 2 := by
  refine ⟨fun μ ν => ?_, fun μ ν => ?_, fun μ ν x s hx => ?_⟩
  · fin_cases μ <;> fin_cases ν <;> simp
    all_goals first
      | exact contDiff_const
      | exact ofReal_contDiff cd_A
      | exact contDiff_const.mul (ofReal_contDiff cd_B)
      | exact ofReal_contDiff (cd_ρw.neg)
  · funext y; fin_cases μ <;> fin_cases ν <;> simp [Tw]
  · fin_cases μ <;> fin_cases ν <;> simp [Tw, far_A x s hx, far_B x s hx, far_ρw x s hx]

theorem schwarz (f : Pt → ℝ) (hf : ContDiff ℝ ∞ f) (a b : Fin 4) : pd (pd f a) b = pd (pd f b) a :=
  funext fun y => pd2_comm (x := y) (contDiff_infty.1 hf 2).contDiffAt a b

theorem pdx_zero' (c : Fin 4) (y : Pt) : pdx (fun _ : Pt => (0 : ℂ)) c y = 0 := by
  simp [pdx, pdc]

theorem diffC {f : Pt → ℝ} {y : Pt} (hf : DifferentiableAt ℝ f y) : DifferentiableAt ℝ (fun z => (f z : ℂ)) y :=
  Complex.ofRealCLM.differentiableAt.comp y hf

theorem divT_Tw (μ : Fin 4) (y : Pt) : divT Tw μ y = 0 := by
  have dA := (cd_A.differentiable (by simp)) y
  have dB := (cd_B.differentiable (by simp)) y
  have dρ := (cd_ρw.differentiable (by simp)) y
  have e1 : pd (pd (pd Φw 3) 3) 0 y = pd (pd (pd Φw 3) 0) 3 y :=
    congrFun (schwarz (pd Φw 3) (contDiff_pd contDiff_Φw 3) 3 0) y
  have e2 : pd (pd (pd Φw 3) 0) 0 y = pd ρw 3 y := by
    rw [schwarz Φw contDiff_Φw 3 0, ρw, schwarz (pd Φw 0) (contDiff_pd contDiff_Φw 0) 3 0]
  have hneg : pd (fun z => -ρw z) 3 y = -pd ρw 3 y := by
    have h4 : HasFDerivAt (fun z => -ρw z) (-fderiv ℝ ρw y) y := dρ.hasFDerivAt.neg
    rw [pd, h4.fderiv]; rfl
  have hA0 : pdx (fun z => (pd (pd Φw 3) 3 z : ℂ)) 0 y = (pd (pd (pd Φw 3) 3) 0 y : ℂ) := by
    rw [show pdx (fun z => (pd (pd Φw 3) 3 z : ℂ)) 0 y = pdc (fun z => (pd (pd Φw 3) 3 z : ℂ)) 0 y by simp [pdx]]
    exact pdc_ofReal dA 0
  have hB : ∀ c : Fin 4, pdc (fun z => -Complex.I * (pd (pd Φw 3) 0 z : ℂ)) c y
      = -Complex.I * (pd (pd (pd Φw 3) 0) c y : ℂ) := fun c => by
    rw [pdc_const_mul _ _ y (diffC dB) c, pdc_ofReal dB c]
  have hD3 : pdc (fun z => ((-ρw z : ℝ) : ℂ)) 3 y = (-pd ρw 3 y : ℂ) := by
    rw [pdc_ofReal (f := fun z => -ρw z) dρ.neg 3, hneg]; push_cast; ring
  have z1 : ∀ ν : Fin 4, Tw 1 ν = fun _ => 0 := fun ν => by funext z; fin_cases ν <;> simp [Tw]
  have z2 : ∀ ν : Fin 4, Tw 2 ν = fun _ => 0 := fun ν => by funext z; fin_cases ν <;> simp [Tw]
  have t00 : Tw 0 0 = fun z => (pd (pd Φw 3) 3 z : ℂ) := by funext z; simp [Tw]
  have t03 : Tw 0 3 = fun z => -Complex.I * (pd (pd Φw 3) 0 z : ℂ) := by funext z; simp [Tw]
  have t30 : Tw 3 0 = fun z => -Complex.I * (pd (pd Φw 3) 0 z : ℂ) := by funext z; simp [Tw]
  have t33 : Tw 3 3 = fun z => ((-ρw z : ℝ) : ℂ) := by funext z; simp [Tw]
  have t01 : Tw 0 1 = fun _ => 0 := by funext z; simp [Tw]
  have t02 : Tw 0 2 = fun _ => 0 := by funext z; simp [Tw]
  have t31 : Tw 3 1 = fun _ => 0 := by funext z; simp [Tw]
  have t32 : Tw 3 2 = fun _ => 0 := by funext z; simp [Tw]
  fin_cases μ <;> simp only [divT, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [t00, t01, t02, t03, hA0, pdx_zero', pdx_zero']
    simp only [pdx, ↓reduceIte, hB, e1]
    ring_nf; simp [Complex.I_sq]
  · simp [z1, pdx_zero']
  · simp [z2, pdx_zero']
  · rw [t30, t31, t32, t33, pdx_zero', pdx_zero']
    simp only [pdx, ↓reduceIte, hB, hD3, e2]
    simp

theorem Tw33 (y : Pt) : Tw 3 3 y = -(ρw y : ℂ) := by simp [Tw]

theorem diff_bw : Differentiable ℝ fun x : Sp => bw x := (bw.contDiff (n := 1)).differentiable one_ne_zero

/-- ∂²Φ/∂t² = 6t φ(x). -/
theorem A_eq (z : Pt) : pd (pd Φw 3) 3 z = 6 * z 3 * bw (sp3 z) := by
  have h1 : pd Φw 3 = fun z => 3 * z 3 ^ 2 * bw (sp3 z) := by
    funext z
    have h := pd_time_mul (g := fun s => s ^ 3) (h := fun x => bw x) (by fun_prop) diff_bw z
    beta_reduce at h
    rw [show Φw = fun z => z 3 ^ 3 * bw (sp3 z) from rfl, h]
    simp
  have h := pd_time_mul (g := fun s => 3 * s ^ 2) (h := fun x => bw x) (by fun_prop) diff_bw z
  beta_reduce at h
  have hd : deriv (fun s : ℝ => 3 * s ^ 2) (z 3) = 6 * z 3 := by
    rw [deriv_const_mul _ (by fun_prop)]; simp; ring
  rw [h1, h, hd]

theorem vint_T00 (t : ℝ) : vint (Tw 0 0) t = ((6 * t * ∫ x, bw x : ℝ) : ℂ) := by
  have h : ∀ x : Sp, Tw 0 0 (pt3 x t) = ((6 * t * bw x : ℝ) : ℂ) := fun x => by
    simp [Tw, A_eq, sp3_pt3]
  simp only [vint, h, integral_complex_ofReal, integral_const_mul]

theorem Tw_zero (i j : Fin 3) (h : ¬(i = 0 ∧ j = 0)) : Tw i.castSucc j.castSucc = fun _ => 0 := by
  funext z; fin_cases i <;> fin_cases j <;> simp_all [Tw]

/-- 𝔍̈_ij(t) = 12 t ∫φ for i = j = 1 and 0 otherwise, by `Eq22` (v): ∫T_ij dV₀ = ½ 𝔍̈_ij. -/
theorem d2Jm_w (i j : Fin 3) (s : ℝ) :
    deriv (deriv (Jm ρw i j)) s = if i = 0 ∧ j = 0 then 12 * s * ∫ x, bw x else 0 := by
  have key := (eq22.2.2 Tw ρw 2 isoSys_Tw divT_Tw Tw33 s).2.2 i j
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Fin.castSucc_zero, vint_T00] at key
    rw [ite_eq_left_iff.2 (fun h' => absurd ⟨rfl, rfl⟩ h')]
    have := Complex.ofReal_inj.1 key
    linarith
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    rw [Tw_zero i j h] at key
    simp only [vint, integral_zero] at key
    have := Complex.ofReal_inj.1 key
    simp at this
    linarith

theorem J3_w (t : ℝ) : J3 ρw t = Matrix.diagonal ![12 * ∫ x, bw x, 0, 0] := by
  ext i j
  have h : deriv (deriv (Jm ρw i j)) = fun s => if i = 0 ∧ j = 0 then 12 * s * ∫ x, bw x else 0 :=
    funext (d2Jm_w i j)
  simp only [J3, Matrix.of_apply, h]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- The hypotheses of `Eq22`–`Eq30` are met by an isolated system that radiates. T is C^∞, symmetric, 0 outside |x| ≤ 2,
with Σ_ν ∂T_μν/∂x_ν = 0 for every μ and T₄₄ = −ρ; its 𝔍⃛ is diag(12C, 0, 0) with C = ∫φ > 0 at every time, so the
bracket of (30) is positive. -/
theorem radiating_witness : ∃ (T : Fin 4 → Fin 4 → Pt → ℂ) (ρ : Pt → ℝ) (a : ℝ), isoSys T a
    ∧ (∀ μ y, divT T μ y = 0) ∧ (∀ y, T 3 3 y = -(ρ y : ℂ)) ∧ ContDiff ℝ 3 ρ
    ∧ (∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0)
    ∧ ∃ C : ℝ, 0 < C ∧ ∀ t, J3 ρ t = Matrix.diagonal ![12 * C, 0, 0] ∧ 0 < brk30 (J3 ρ t) := by
  refine ⟨Tw, ρw, 2, isoSys_Tw, divT_Tw, Tw33, contDiff_infty.1 cd_ρw 3, far_ρw, ∫ x, bw x, bw.integral_pos,
    fun t => ⟨J3_w t, ?_⟩⟩
  have hC : 0 < ∫ x, bw x := bw.integral_pos
  rw [J3_w]
  simp [brk30, Fin.sum_univ_three, Matrix.diagonal]
  nlinarith

/-! ### Further lemmas, continued -/

/-! #### (28) is the only invariant scalar with the value of p. 164 at (1, 0, 0), on unit directions -/

/-- Every scalar S′(A, α) unchanged under A ↦ QAQᵀ, α ↦ Qα for orthogonal Q that is ((A₂₂ − A₃₃)/2)² + A₂₃² at
α = (1, 0, 0) for symmetric A is (28) at every unit α: no restriction to the four scalars of p. 164 is needed. -/
theorem S28_unique_invariant (S' : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → ℝ)
    (hinv : ∀ (A Q : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ), Qᵀ * Q = 1 → S' (Q * A * Qᵀ) (Q *ᵥ α) = S' A α)
    (he1 : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A → S' A ![1, 0, 0] = brk27 A)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ = A) (α : Fin 3 → ℝ) (hα : ∑ i, α i ^ 2 = 1) :
    S' A α = S28 A α := by
  obtain ⟨Q, hQ, hQα⟩ := exists_frame α hα
  have hs : (Q * A * Qᵀ)ᵀ = Q * A * Qᵀ := conj_symm hA Q
  rw [← hinv A Q α hQ, hQα, he1 _ hs, ← S28_e1 hs, ← hQα, S28_conj hQ]

/-- Off the unit sphere the value at (1, 0, 0) does not fix S: S + (Σα² − 1)(Σ A_μμ)² is invariant and agrees with
(28) at (1, 0, 0), and differs from it at A = 1, α = 0. -/
theorem S28_not_unique_off_sphere :
    ∃ S' : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → ℝ,
      (∀ (A Q : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ), Qᵀ * Q = 1 → S' (Q * A * Qᵀ) (Q *ᵥ α) = S' A α)
      ∧ (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A → S' A ![1, 0, 0] = brk27 A)
      ∧ S' 1 0 ≠ S28 1 0 := by
  refine ⟨fun A α => S28 A α + (α ⬝ᵥ α - 1) * A.trace ^ 2, fun A Q α hQ => ?_, fun A hA => ?_, ?_⟩
  · simp only [S28_conj hQ, dot_Q hQ, trace_conj hQ]
  · simp [S28_e1 hA, dotProduct, Fin.sum_univ_three]
  · simp [S28, Matrix.trace, Matrix.one_apply]

/-! #### The wave of (25), (26) is a gravitational wave: (5) and (6) with T = 0 -/

theorem aProper_lin (x y : ℂ) (μ ν : Fin 4) :
    aProper x y μ ν = aProper 1 0 μ ν * x + aProper 0 1 μ ν * y := by
  fin_cases μ <;> fin_cases ν <;> simp [aProper]

/-- (5) for an array M(t − x₁): Σ_α ∂M_μα/∂x_α = Σ_α c′_α M′_μα. -/
theorem div5x_mw (M : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (y : Pt)
    (h : ∀ α β, DifferentiableAt ℝ (fun s => M s α β) (y 3 - y 0)) (μ : Fin 4) :
    div5x (fun z => M (z 3 - z 0)) μ y = ∑ α, cv α * deriv (fun s => M s μ α) (y 3 - y 0) := by
  have hp : ∀ α, pdx (fun z : Pt => M (z 3 - z 0) μ α) α y = cv α * deriv (fun s => M s μ α) (y 3 - y 0) :=
    fun α => pdx_tw (fun s => M s μ α) y (h μ α) α
  simp only [div5x, hp]

/-- (6) with T = 0 for an array M(t − x₁) whose entry is C¹ with a differentiable derivative: Σ_α c′_α² = 0. -/
theorem box6x_mw (M : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (y : Pt) (μ ν : Fin 4)
    (h1 : Differentiable ℝ (fun s => M s μ ν)) (h2 : DifferentiableAt ℝ (deriv fun s => M s μ ν) (y 3 - y 0)) :
    box6x (fun z => M (z 3 - z 0)) μ ν y = 0 := by
  have key : ∀ α, pdx (fun z => pdx (fun w : Pt => M (w 3 - w 0) μ ν) α z) α y
      = cv α ^ 2 * deriv (deriv fun s => M s μ ν) (y 3 - y 0) := by
    intro α
    have e : (fun z => pdx (fun w : Pt => M (w 3 - w 0) μ ν) α z)
        = fun z : Pt => cv α * deriv (fun s => M s μ ν) (z 3 - z 0) :=
      funext fun z => pdx_tw (fun s => M s μ ν) z (h1 _) α
    have hh : pdx (fun z : Pt => cv α * deriv (fun s => M s μ ν) (z 3 - z 0)) α y
        = cv α * deriv (fun s => cv α * deriv (fun s => M s μ ν) s) (y 3 - y 0) :=
      pdx_tw (fun s => cv α * deriv (fun s => M s μ ν) s) y (h2.const_mul (cv α)) α
    rw [e, hh, deriv_const_mul _ h2]
    ring
  calc box6x (fun z => M (z 3 - z 0)) μ ν y
      = ∑ α, cv α ^ 2 * deriv (deriv fun s => M s μ ν) (y 3 - y 0) := Finset.sum_congr rfl fun α _ => key α
    _ = 0 := by rw [← Finset.sum_mul, sum_cv_sq, zero_mul]

/-- The wave along x₁ with (γ′₂₂ − γ′₃₃)/2 = a(t − x₁), γ′₂₃ = b(t − x₁) satisfies the coordinate condition (5) and
(6) with T = 0 at every point, and has γ′ = 0 (so γ = γ′), for a, b C¹ with derivatives differentiable there. -/
theorem waveTT_vacuum (a b : ℝ → ℂ) (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (y : Pt)
    (ha' : DifferentiableAt ℝ (deriv a) (y 3 - y 0)) (hb' : DifferentiableAt ℝ (deriv b) (y 3 - y 0)) :
    (∀ μ, div5x (waveTT a b) μ y = 0) ∧ (∀ μ ν, box6x (waveTT a b) μ ν y = 0) ∧ trx (waveTT a b) y = 0 := by
  set M : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun s => aProper (a s) (b s) with hMdef
  have hW : waveTT a b = fun z => M (z 3 - z 0) := rfl
  have hent : ∀ μ ν, (fun s => M s μ ν) = fun s => aProper 1 0 μ ν * a s + aProper 0 1 μ ν * b s :=
    fun μ ν => funext fun s => aProper_lin (a s) (b s) μ ν
  have hd : ∀ μ ν, Differentiable ℝ (fun s => M s μ ν) := fun μ ν => by
    rw [hent]; exact (ha.const_mul _).add (hb.const_mul _)
  have hder : ∀ μ ν, deriv (fun s => M s μ ν) = fun s => aProper 1 0 μ ν * deriv a s + aProper 0 1 μ ν * deriv b s :=
    fun μ ν => by
      rw [hent]; funext s
      exact (((ha s).hasDerivAt.const_mul _).add ((hb s).hasDerivAt.const_mul _)).deriv
  refine ⟨fun μ => ?_, fun μ ν => ?_, ?_⟩
  · rw [hW, div5x_mw M y (fun α β => hd α β _) μ, Fin.sum_univ_four]
    simp only [hder]
    fin_cases μ <;> simp [cv, aProper]
  · rw [hW]
    refine box6x_mw M y μ ν (hd μ ν) ?_
    rw [hder]
    exact (ha'.const_mul _).add (hb'.const_mul _)
  · simp [trx, waveTT, aProper, Fin.sum_univ_four]

/-- For ρ C⁴ and 0 outside |x| ≤ a, the wave of (25), (26) in t − x₁ satisfies (5) and (6) with T = 0 everywhere
("(25), (26) stellen also Gravitationswellen dar"). -/
theorem wave27_vacuum (κ R a : ℝ) (ρ : Pt → ℝ) (hρ : ContDiff ℝ 4 ρ)
    (hz : ∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) (y : Pt) :
    (∀ μ, div5x (wave27 κ R ρ) μ y = 0) ∧ (∀ μ ν, box6x (wave27 κ R ρ) μ ν y = 0) := by
  have hρ3 : ContDiff ℝ 3 ρ := hρ.of_le (by norm_num)
  have h1 : ContDiff ℝ 3 (dtE ρ) := contDiff_dtE (n := 3) hρ
  have h2 : ContDiff ℝ 2 (dtE (dtE ρ)) := contDiff_dtE (n := 2) h1
  have h3 : ContDiff ℝ 1 (dtE (dtE (dtE ρ))) := contDiff_dtE (n := 1) h2
  have hz3 := dtE_far (dtE_far (dtE_far hz))
  have hdp : ∀ i j, deriv (prof κ R ρ i j) = fun s => ((-(κ / (4 * Real.pi * R)) * J3 ρ s i j : ℝ) : ℂ) :=
    fun i j => funext fun s => (hasDerivAt_prof hρ3 hz κ R i j s).deriv
  have hJ : ∀ i j, (fun s => J3 ρ s i j) = Jm (dtE (dtE (dtE ρ))) i j := fun i j =>
    funext fun s => by rw [J3_eq hρ3 hz s, Matrix.of_apply]
  have hdd : ∀ i j, DifferentiableAt ℝ (deriv (prof κ R ρ i j)) (y 3 - y 0) := fun i j => by
    rw [hdp]
    have hJd : DifferentiableAt ℝ (fun s => J3 ρ s i j) (y 3 - y 0) := by
      rw [hJ]; exact (hasDerivAt_Jm h3 hz3 i j _).differentiableAt
    exact ((hJd.const_mul (-(κ / (4 * Real.pi * R)))).hasDerivAt.ofReal_comp).differentiableAt
  have hpd : ∀ i j, Differentiable ℝ (prof κ R ρ i j) := fun i j s =>
    (hasDerivAt_prof hρ3 hz κ R i j s).differentiableAt
  have hA : Differentiable ℝ (fun s => (prof κ R ρ 1 1 s - prof κ R ρ 2 2 s) / 2) :=
    ((hpd 1 1).sub (hpd 2 2)).div_const 2
  have hAd : deriv (fun s => (prof κ R ρ 1 1 s - prof κ R ρ 2 2 s) / 2)
      = fun s => (deriv (prof κ R ρ 1 1) s - deriv (prof κ R ρ 2 2) s) / 2 := by
    funext s
    exact (((hpd 1 1 s).hasDerivAt.sub (hpd 2 2 s).hasDerivAt).div_const 2).deriv
  have hA' : DifferentiableAt ℝ (deriv fun s => (prof κ R ρ 1 1 s - prof κ R ρ 2 2 s) / 2) (y 3 - y 0) := by
    rw [hAd]; exact ((hdd 1 1).sub (hdd 2 2)).div_const 2
  obtain ⟨hdiv, hbox, -⟩ := waveTT_vacuum _ _ hA (hpd 1 2) y hA' (hdd 1 2)
  exact ⟨hdiv, hbox⟩

/-! #### Two points of the docstrings -/

/-- `ext20`'s docstring needs A symmetric: for A₂₁ = 1 alone (Lean's (1, 0)) and α = (1, 0, 0), ext20 is −1, while
PAP = 0 and A₂₂² + 2A₂₃² + A₃₃² = 0. -/
theorem ext20_nonsymm :
    ext20 !![0, 0, 0; 1, 0, 0; 0, 0, 0] ![1, 0, 0] = -1
    ∧ (1 - Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0]) * !![(0 : ℝ), 0, 0; 1, 0, 0; 0, 0, 0]
        * (1 - Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0]) = 0 := by
  constructor
  · simp [ext20, Fin.sum_univ_three]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMulVec, Matrix.one_apply]

/-- The earlier paper's total ϰ/24π Σ 𝔍⃛² exceeds 4πR² times the mean over directions of the invariant extension of
its directional value ϰ/64π²R² (𝔍⃛₂₂² + 2𝔍⃛₂₃² + 𝔍⃛₃₃²) by ϰ/80π times the bracket of (30). -/
theorem earlier_gap (κ R : ℝ) (hR : R ≠ 0) (K : Matrix (Fin 3) (Fin 3) ℝ) (hK : Kᵀ = K) :
    κ / (24 * Real.pi) * ∑ μ, ∑ ν, K μ ν ^ 2
      - 4 * Real.pi * R ^ 2 * (κ / (64 * Real.pi ^ 2 * R ^ 2) * dmean (fun α => ext20 K ⇑α))
      = κ / (80 * Real.pi) * brk30 K := by
  rw [mean_ext20 hK, brk30]
  field_simp
  ring

/-! #### The mean over directions is the mean for Mathlib's surface measure on the unit sphere -/

open scoped Pointwise in
/-- x ↦ x/|x| carries Lebesgue measure on the unit ball to ⅓ of the surface measure `volume.toSphere`. -/
theorem map_dir : Measure.map (fun x : Sp => ‖x‖⁻¹ • x) ((volume : Measure Sp).restrict (Metric.ball 0 1))
    = (3 : ENNReal)⁻¹ • Measure.map Subtype.val (volume : Measure Sp).toSphere := by
  have hφ : Measurable (fun x : Sp => ‖x‖⁻¹ • x) := measurable_norm.inv.smul measurable_id
  ext B hB
  have hset : ((fun x : Sp => ‖x‖⁻¹ • x) ⁻¹' B ∩ Metric.ball 0 1) \ {0}
      = Set.Ioo (0 : ℝ) 1 • (Metric.sphere (0 : Sp) 1 ∩ B) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      Set.mem_singleton_iff, Set.mem_smul, Set.mem_Ioo, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨⟨hxB, hx1⟩, hx0⟩
      refine ⟨‖x‖, ⟨norm_pos_iff.2 hx0, hx1⟩, ‖x‖⁻¹ • x, ⟨norm_dir x hx0, hxB⟩, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_smul]
    · rintro ⟨r, ⟨hr0, hr1⟩, u, ⟨hu, huB⟩, rfl⟩
      have hn : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr0.le]
      refine ⟨⟨?_, by rw [hn]; exact hr1⟩, ?_⟩
      · rw [hn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]; exact huB
      · intro h0
        have := congrArg norm h0
        rw [hn, norm_zero] at this
        exact hr0.ne' this
  rw [Measure.map_apply hφ hB, Measure.restrict_apply (hφ hB), Measure.smul_apply,
    Measure.map_apply measurable_subtype_coe hB,
    Measure.toSphere_apply' _ (measurable_subtype_coe hB), Subtype.image_preimage_coe,
    ← measure_sdiff_null (measure_singleton (0 : Sp)), hset, finrank_euclideanSpace_fin, smul_eq_mul,
    ← mul_assoc, Nat.cast_ofNat, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- For every measurable f, `dmean f` is the mean of f over the unit sphere for Mathlib's surface measure
`volume.toSphere`: ∫ f dσ / σ(S²). -/
theorem dmean_eq_toSphere {f : Sp → ℝ} (hf : Measurable f) :
    dmean f = (∫ u, f u ∂(volume : Measure Sp).toSphere) / ((volume : Measure Sp).toSphere Set.univ).toReal := by
  have hφ : Measurable (fun x : Sp => ‖x‖⁻¹ • x) := measurable_norm.inv.smul measurable_id
  have h1 : ∫ x in Metric.ball (0 : Sp) 1, f (‖x‖⁻¹ • x) = (3 : ℝ)⁻¹ * ∫ u, f u ∂(volume : Measure Sp).toSphere := by
    rw [← integral_map hφ.aemeasurable hf.aestronglyMeasurable, map_dir, integral_smul_measure,
      (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).integral_map]
    simp [ENNReal.toReal_inv]
  have h2 : ((volume : Measure Sp).toSphere Set.univ).toReal = 3 * (volume (Metric.ball (0 : Sp) 1)).toReal := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, ENNReal.toReal_mul]
    simp
  rw [dmean, h1, h2]
  field_simp [vol_ball_pos.ne']

end

end Einstein1918.Gravitationswellen
