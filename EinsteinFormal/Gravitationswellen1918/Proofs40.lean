import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Gravitationswellen1918.Proofs39
import EinsteinFormal.Gravitationswellen1918.Statements40

/-!
# Proofs for *Über Gravitationswellen* (1918), § 2, leg 40

The ten Props of `Statements40.lean`.

* p. 156: −1 + εγ = (−1)(1 + ε(−γ)), so its determinant is 1 − ε Σ_α γ_αα + ε² P(ε) for a polynomial P
  (`gamFam_factor`, `det_gamFam_expand`, through Mathlib's `Matrix.det_one_add_smul`), with the derivative −Σ_α γ_αα
  at 0 (`hasDerivAt_det_gamFam`); for γ′_44 = A/r, ∂(A/r)/∂x_c = −A x_c/r³ where r ≠ 0 (`pd_A_div_rr`, `pd_pm`),
  ∂/∂x₄ = 0 (`pd3_A_div_rr`), and near a point with r ≠ 0 the field is leg 37's `ballPot` of a sphere of radius r/2,
  harmonic outside it by leg 37's `eq68a` (`pd2_congr`); `eqDet156`.
* p. 157: (i) the third row by subtracting the first from the second; (ii) ∂g^ϱσ/∂x_μ through the derivative of the
  inverse on the open interior of {det ≠ 0} (the 4 November layer's `pd_inv`), which is ε times −Σ_pq g^ϱp
  ∂γ_pq/∂x_μ g^qσ with the inverse continuous in ε at 0 (leg 39's `contAt_inv_gamFam`; `energy157_ii`); (iii)
  √g · εT by leg 37's `hasDerivAt_of_eq_mul`; (iv) by expansion; `eqEnergy157`.
* (10): T^μσ along `gamFam` as in (iii) (`eq10` (i)); dx/ds over ℂ with √(1 − |v|²)² = 1 − |v|² (`uC_sq`), the
  three values by rewriting i · i = −1; `eq10`.
* (11), (11a): `gp11` does not depend on x₄ (leg 39's `pd3_eq_zero_of_inv`, `ballPot_shift4`), so (6) is leg 39's
  `eq7` inside and outside the sphere; the value outside and (11a) entry by entry (`gp11_apply`, `eq11`, `eq11a`).
* (12): ds² over ℂ with dx₄ = i dt is −((1 + a)|dx|² − (1 − a)dt²) (i² = −1); the speed by cross-multiplication for
  1 + a ≠ 0; the derivatives of √((1 − a)/(1 + a)) and 1/√(1 + a) at 0; the rod by `sq_eq_sq₀`; `eq12`.
* (13): t_μσ of (9) for γ′_44 = A/r in closed form (`t9_pm`), then A = ϰM/2π; `eq13`.
* (8), (9): the bracket of p. 157 as a linear combination of four sums `sP1`–`sP4` (`brk157_fun`, `brk157lit_fun`,
  `t9err_fun`), differentiated term by term where γ′ is C² at the point (`pd_lin4`, `pd_sP1`–`pd_sP4`, through the
  product rules `pd_mulpd`, `pd_sqpd`), with ∂ of (3a) (`pd_prime3`) and of γ′ (`pd_trp`, `pd2_trp`); with T from
  (6), the right side of (8) minus the divergence vanishes after the six exchanges ∂²_cd → ∂²_dc (c > d) by Schwarz
  (the 4 November layer's `pd2_comm`) and `ring`, μ split into its four values (`fin4_cases`, `eq8_i`); the printed
  bracket with one λ differs from it by (1/16ϰ)(Σ_k 2 ∂_kγ′ ∂_k∂_μγ′ − 2 ∂_λγ′ ∂_λ∂_μγ′) (`lit_sub`), which for
  `hW157` at (1, 1, 0, 0) is 1/2ϰ at μ = 2 for λ = 1 and at μ = 1 for λ = 2, 3, 4 (`pd2_sqi`, `pd_q`, `pd2_q`,
  `cd2_hW157`, `box6_hW157`, `trp_hW157`, `eq8_iii`); `eq8`.
* The footnote of p. 157: (i) by `pd_prime3`; (ii) for γ′_44 = x₁² (`h44Sq_apply`, `pd2_sqi`); (iii) as (8), with
  `t9err` (`pd_t9err`, `eqFn_iii`); `eqFn157`.
* p. 159: (i) the sums of `kt159` reordered into H of (47a) and the second term of (50) (`eq159_i`). For η + p h with
  h differentiable at the point, {μν, τ} = p CC(p), CC(p) = Σ_α gup(η + p h)^τα [μν, α]_h (`pd_fam`, `chr23_fam`), so
  ϰt_σ^α = p² KQ(p) (`kt159_fam`); KQ is continuous at 0 through the inverse (leg 29's `contDiffAt_inv4`;
  `gup_cont`, `CC_cont`, `KQ_cont`), so ϰt_σ^α/p² → KQ(0) through p ≠ 0 (`tendsto_fam`), and KQ(0) uses η⁻¹ = η
  (`gup_fam0`, `CC0`). For `g4b α` = η + α h4 (leg 8's `g4b_eq`) KQ(0) = 0 in all sixteen components (`KQ_h4`,
  through `rr_pows`); for `gDS q` = η + q hDS (`hDS`, `gDS_eq`, `pd_hDS`, `diff_hDS`) it is `LDS` (`KQ_hDS`), and
  LDS · (ϰM/4π)² = −ϰ t_ασ of (13) (`LDS_link`); the determinant of `g4b` is leg 8's `det_g4b`; `eq159`.
* Further lemmas: γ = Σ_α γ_αα = −γ′ (`trp_prime3`), so γ = 0 near a point where (6) holds with ϰ ≠ 0 forces Σ_α T_αα =
  0 there (`trace_forces_source`); `Eq12` (ii)'s premise has a solution exactly when a ≤ 1 (`eq12_premise_iff`); the
  formula of p. 159 for `g4b α` is O(α³) (`eq159_bigO`, through `gup_diff`, `CC_diff`, `KQ_diff`, `kt159_bigO`). The
  lowering of `EqEnergy157` (iv) with the declared index convention (`lower_first`), the same as the stated one for
  symmetric arrays (`lower_symm`), as t of (9) is (`t9_symm`); the right side of the third row of p. 157 is −ε² times
  that of (8) plus o(ε²) (`energy_rhs_order2`); the field quoted on p. 159 with x₄ = it (`toImag`, `toImag_apply`,
  `det_toImag`, `g4b_imag`); |gDS q| has the first-order part −2/r ≠ 0 (`gDS_det`); x = x′(1 + q/2r′) carries `g4b q`
  into `gDS q` to first order (`xiDS`, `hxiDS`, `pd_xiDS`, `gpull_g4b_eq`, `gDS_pull_g4b`); the printed row of p. 157
  also fails for γ′_44 = x₁² + x₂², which satisfies (5) (`hW44`, `TW44`, `hW44_apply`, `cd2_hW44`, `div5_hW44`,
  `box6_hW44`, `trp_hW44`, `eq8_iii_gauge`).
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt pd pd2 br chr pd_eq_of_eventuallyEq pd_add pd_sub pd_neg pd_sum pd_const pd_const_mul pd_mul
  pd2_comm differentiableAt_pd differentiableAt_det pd_inv)
open Einstein1915.Nov18 (rr xs ee tt h4 Dh eta4 g4b g4b_eq g4b_apply g4b_zero eta4_inv rr_sq pd_rr contDiffAt_rr
  pd_div_fun differentiableAt_div_fun contDiffAt_h4 pd_h4 det_g4b)
open Einstein1916.Grundlage (delta lap3 ballPot ballMass gup gup_eq chr23 rhs50 H47a Gam45 divT pd_coord' pd_cmul
  pd2_zero pd_sq_coord hasDerivAt_mul_self hasDerivAt_of_eq_mul contAt_sum contDiffAt_inv4)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1918.Gravitationswellen

/-! ## p. 156: the determinant along (1) -/

theorem gamFam_factor (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (z : Pt) :
    gamFam γ ε z = (-1 : Matrix (Fin 4) (Fin 4) ℝ) * (1 + ε • (-γ z)) := by
  simp only [gamFam, neg_mul, one_mul, neg_add, smul_neg, neg_neg]

theorem det_gamFam_expand (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt) (ε : ℝ) :
    (gamFam γ ε z).det = 1 + ε * (-(∑ α, γ z α α)
      + (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • (-γ z).map Polynomial.C)).divX.divX.eval ε * ε) := by
  rw [gamFam_factor, Matrix.det_mul, Matrix.det_one_add_smul]
  simp [Matrix.det_neg, Matrix.trace]
  ring

theorem hasDerivAt_det_gamFam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt) :
    HasDerivAt (fun ε => (gamFam γ ε z).det) (-∑ α, γ z α α) 0 := by
  set P := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • (-γ z).map Polynomial.C)).divX.divX
  have hc : ContinuousAt (fun ε => -(∑ α, γ z α α) + P.eval ε * ε) 0 :=
    continuousAt_const.add ((Polynomial.continuous P).continuousAt.mul continuousAt_id)
  have h1 := (hasDerivAt_mul_self hc).const_add 1
  rw [show (fun ε => (gamFam γ ε z).det) = fun ε => 1 + ε * (-(∑ α, γ z α α) + P.eval ε * ε) from
    funext (det_gamFam_expand γ z)]
  refine h1.congr_deriv ?_
  simp

theorem pd2_congr {f h : Pt → ℝ} {y : Pt} (hfh : f =ᶠ[𝓝 y] h) (a b : Fin 4) : pd2 f a b y = pd2 h a b y := by
  show pd (pd f a) b y = pd (pd h a) b y
  apply pd_eq_of_eventuallyEq
  filter_upwards [hfh.eventuallyEq_nhds] with z hz
  exact pd_eq_of_eventuallyEq hz a

/-- ∂(A/r)/∂x_c = −A x_c/r³ (0 for c = 4) where r ≠ 0. -/
theorem pd_A_div_rr (A : ℝ) {x : Pt} (hx : rr x ≠ 0) (c : Fin 4) :
    pd (fun z => A / rr z) c x = -(A * xs x c / rr x ^ 3) := by
  have hr : DifferentiableAt ℝ rr x := (contDiffAt_rr hx).differentiableAt (by norm_num)
  rw [pd_div_fun (differentiableAt_const A) hr hx c, pd_const, pd_rr hx]
  field_simp
  ring

theorem pm_apply (A : ℝ) (z : Pt) (a b : Fin 4) : pm A z a b = if a = 3 ∧ b = 3 then A / rr z else 0 := rfl

theorem pd_pm (A : ℝ) {x : Pt} (hx : rr x ≠ 0) (a b c : Fin 4) :
    pd (fun z => pm A z a b) c x = if a = 3 ∧ b = 3 then -(A * xs x c / rr x ^ 3) else 0 := by
  by_cases hab : a = 3 ∧ b = 3
  · simp only [pm_apply, hab, and_self, ite_true]; exact pd_A_div_rr A hx c
  · simp only [pm_apply, hab, ite_false, pd_const]

theorem pd3_A_div_rr (A : ℝ) (x : Pt) : pd (fun z => A / rr z) 3 x = 0 :=
  pd3_eq_zero_of_inv (f := fun z => A / rr z) (fun z t => by simp only [rr_shift4]) x

theorem trp_pm (A : ℝ) : trp (pm A) = fun z => A / rr z := by
  funext z; simp [trp, pm_apply]

theorem eqDet156 : EqDet156 := by
  refine ⟨fun γ z => ⟨?_, hasDerivAt_det_gamFam γ z⟩, fun A y hA hy => ⟨fun μ => ?_, fun μ ν => ?_, ?_, ?_⟩⟩
  · norm_num [gamFam, Matrix.det_neg]
  · simp only [div5, Fin.sum_univ_four]
    fin_cases μ <;> simp [pm_apply, pd_const, pd3_A_div_rr]
  · by_cases h : μ = 3 ∧ ν = 3
    · obtain ⟨rfl, rfl⟩ := h
      have hs : ∀ z, pd (fun w => pm A w 3 3) 3 z = 0 := fun z => pd3_A_div_rr A z
      rw [box6_static hs]
      have hb : ∀ᶠ z in 𝓝 y, (fun w => pm A w 3 3) z = ballPot (-(A / (4 * Real.pi / 3 * 1 * (rr y / 2) ^ 3))) 1
          (rr y / 2) z := by
        have hr0 : 0 < rr y := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hy)
        have hev : ∀ᶠ z in 𝓝 y, rr y / 2 < rr z :=
          (Einstein1915.Nov18.continuous_rr.continuousAt).eventually (lt_mem_nhds (by linarith))
        filter_upwards [hev] with z hz
        have hz0 : rr z ≠ 0 := by linarith
        simp only [pm_apply, and_self, ite_true, ballPot, not_le.mpr hz, ite_false]
        field_simp
      have hR : 0 ≤ rr y / 2 := by have := Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2); unfold rr; linarith
      have hlt : rr y / 2 < rr y := by
        have hr0 : 0 < rr y := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hy)
        linarith
      simp only [lap3, pd2_congr hb]
      exact Einstein1916.Grundlage.eq68a.2.2.1 _ 1 _ y hR hlt
    · have e : (fun z => pm A z μ ν) = fun _ => (0 : ℝ) := funext fun z => by simp [pm_apply, h]
      simp only [box6, e, pd2_zero, Finset.sum_const_zero]
  · simp [prime3, pm_apply, delta]; ring
  · have : ∑ α, prime3 (pm A) y α α = -(A / rr y) := by
      simp [prime3, pm_apply, delta]; ring
    rw [this, neg_ne_zero]; exact div_ne_zero hA hy

theorem det_gamFam_zero (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt) : (gamFam γ 0 z).det = 1 := by
  norm_num [gamFam, Matrix.det_neg]

/-! ## p. 157: the rows of the general theory and the replacements -/

theorem gamFam_entry_diff {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hγ : ∀ a b, DifferentiableAt ℝ (fun z => γ z a b) y) (ε : ℝ) (a b : Fin 4) :
    DifferentiableAt ℝ (fun z => gamFam γ ε z a b) y := by
  have e : (fun z => gamFam γ ε z a b) = fun z => -(if a = b then (1 : ℝ) else 0) + ε * γ z a b :=
    funext fun z => gamFam_apply γ ε z a b
  rw [e]; exact (differentiableAt_const _).add ((hγ a b).const_mul ε)

set_option maxHeartbeats 1000000 in
theorem energy157_ii {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hγ : ∀ a b, DifferentiableAt ℝ (fun z => γ z a b) y) (ϱ σ μ : Fin 4) :
    HasDerivAt (fun ε => pd (fun z => (gamFam γ ε z)⁻¹ ϱ σ) μ y) (-pd (fun z => γ z ϱ σ) μ y) 0 := by
  set F : ℝ → ℝ := fun ε =>
    -∑ p, ∑ q, (gamFam γ ε y)⁻¹ ϱ p * pd (fun z => γ z p q) μ y * (gamFam γ ε y)⁻¹ q σ with hFdef
  have hF : ContinuousAt F 0 := by
    have h1 : ∀ p q, ContinuousAt
        (fun ε => (gamFam γ ε y)⁻¹ ϱ p * pd (fun z => γ z p q) μ y * (gamFam γ ε y)⁻¹ q σ) 0 := fun p q =>
      ((contAt_inv_gamFam γ y ϱ p).fun_mul continuousAt_const).fun_mul (contAt_inv_gamFam γ y q σ)
    have h2 : ContinuousAt
        (fun ε => ∑ p, ∑ q, (gamFam γ ε y)⁻¹ ϱ p * pd (fun z => γ z p q) μ y * (gamFam γ ε y)⁻¹ q σ) 0 :=
      contAt_sum _ fun p => contAt_sum _ fun q => h1 p q
    exact h2.fun_neg
  have hF0 : F 0 = -pd (fun z => γ z ϱ σ) μ y := by
    simp [hFdef, inv_gamFam0, Matrix.one_apply]
  have hdet0 : ∀ᶠ ε in 𝓝 (0 : ℝ), (gamFam γ ε y).det ≠ 0 :=
    (hasDerivAt_det_gamFam γ y).continuousAt.eventually_ne (by rw [det_gamFam_zero]; norm_num)
  have hev : (fun ε => pd (fun z => (gamFam γ ε z)⁻¹ ϱ σ) μ y) =ᶠ[𝓝 0] fun ε => ε * F ε := by
    filter_upwards [hdet0] with ε hε
    have hM : ∀ i j, DifferentiableAt ℝ (fun z => gamFam γ ε z i j) y := gamFam_entry_diff hγ ε
    have hnhds : {z | (gamFam γ ε z).det ≠ 0} ∈ 𝓝 y := (differentiableAt_det hM).continuousAt.eventually_ne hε
    have hU : y ∈ interior {z | (gamFam γ ε z).det ≠ 0} := mem_interior_iff_mem_nhds.mpr hnhds
    rw [pd_inv isOpen_interior hU hM (fun z hz => interior_subset hz) ϱ σ μ]
    simp only [pd_gamFam, hFdef, mul_neg, Finset.mul_sum]
    arith_congr
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  exact ((hasDerivAt_mul_self hF).congr_of_eventuallyEq hev).congr_deriv hF0

theorem eqEnergy157 : EqEnergy157 := by
  refine ⟨fun g TM tM TL y μ hd h1 h2 => ?_, fun γ y hγ ϱ σ μ => ⟨?_, energy157_ii hγ ϱ σ μ⟩,
    fun γ T y ϱ σ => ?_, fun γ t ε y ϱ σ => ?_⟩
  · have e : ∑ σ, pd (fun z => TM σ μ z + tM σ μ z) σ y = divT TM μ y + divT tM μ y := by
      simp only [divT, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => pd_add (hd σ).1 (hd σ).2 σ
    linarith
  · simp only [inv_gamFam0]; exact pd_const _ μ
  · have hc : ContinuousAt (fun ε => Real.sqrt ((gamFam γ ε y).det) * T ϱ σ y) 0 :=
      ((hasDerivAt_det_gamFam γ y).continuousAt.sqrt).mul continuousAt_const
    have h := hasDerivAt_of_eq_mul (f := fun ε => Real.sqrt ((gamFam γ ε y).det) * (ε * T ϱ σ y))
      (fun ε => by ring) hc
    refine h.congr_deriv ?_
    simp [det_gamFam_zero]
  · simp only [gamFam_apply, Fin.sum_univ_four]
    fin_cases σ <;> simp <;> ring

/-! ## p. 158: (10) -/

theorem uC_sq {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 1) :
    ((Real.sqrt (1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) : ℝ) : ℂ) ^ 2
      = 1 - ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring

theorem eq10 : Eq10 := by
  refine ⟨fun γ T y μ σ => ?_, fun v hv => ?_, fun ρ μ σ => ?_⟩
  · have hc : ContinuousAt (fun ε => ∑ a, ∑ b, (gamFam γ ε y)⁻¹ μ a * (gamFam γ ε y)⁻¹ σ b * T a b y) 0 :=
      contAt_sum _ fun a => contAt_sum _ fun b =>
        ((contAt_inv_gamFam γ y μ a).mul (contAt_inv_gamFam γ y σ b)).mul continuousAt_const
    have h := hasDerivAt_of_eq_mul
      (f := fun ε => ∑ a, ∑ b, (gamFam γ ε y)⁻¹ μ a * (gamFam γ ε y)⁻¹ σ b * (ε * T a b y))
      (fun ε => by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring) hc
    refine h.congr_deriv ?_
    simp [inv_gamFam0, Matrix.one_apply]
  · set s : ℂ := ((Real.sqrt (1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) : ℝ) : ℂ) with hs
    have hs2 := uC_sq hv
    rw [← hs] at hs2
    have hs0 : s ≠ 0 := by
      rw [hs]; exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
    have hw : (1 : ℂ) - ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) ≠ 0 := by
      rw [← hs2]; exact pow_ne_zero 2 hs0
    refine ⟨?_, fun ρ => ?_, fun ρ k => ?_⟩
    · simp only [uC, ← hs, Fin.sum_univ_four]
      simp
      field_simp
      linear_combination (-1 : ℂ) * hs2 + (-1 : ℂ) * Complex.I_sq
    · have hI : Complex.I / s * (Complex.I / s) = -1 / (1 - ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2)) := by
        rw [div_mul_div_comm, Complex.I_mul_I, ← pow_two, hs2]
      simp only [uC, ← hs]
      simp only [Fin.isValue, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      rw [mul_assoc, hI]
      push_cast
      ring
    · have hk : ∀ w : ℂ, w / s * (Complex.I / s)
          = Complex.I * w / (1 - ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2)) := by
        intro w; rw [div_mul_div_comm, ← pow_two, hs2, mul_comm w]
      simp only [uC, ← hs]
      fin_cases k <;> simp only [Fin.isValue, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] <;>
        simp <;> rw [mul_assoc, hk] <;> ring
  · fin_cases μ <;> fin_cases σ <;> simp [uC]
    rw [mul_assoc, Complex.I_mul_I, mul_neg_one]

/-! ## p. 158: (11) and (11a) -/

theorem gp11_apply (κ ρ₀ R : ℝ) (z : Pt) (a b : Fin 4) :
    gp11 κ ρ₀ R z a b = if a = 3 ∧ b = 3 then ballPot (κ / (2 * Real.pi)) (-ρ₀) R z else 0 := rfl

theorem eq11 : Eq11 := by
  intro κ ρ₀ R hρ hR
  refine ⟨fun μ y => ?_, fun μ ν y hy => ?_, fun x hx => ⟨?_, fun μ ν h => by simp [gp11_apply, h]⟩⟩
  · simp only [div5, Fin.sum_univ_four]
    fin_cases μ <;> simp [gp11_apply, pd_const, pd3_eq_zero_of_inv (ballPot_shift4 _ _ _)]
  · by_cases h : μ = 3 ∧ ν = 3
    · obtain ⟨rfl, rfl⟩ := h
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · rw [(eq7.2.1 (gp11 κ ρ₀ R) 3 3 (κ / (2 * Real.pi)) (-ρ₀) R κ y (fun z => by simp [gp11_apply])
          (neg_ne_zero.2 hρ) hlt).2 rfl]
        simp [T10rest, hlt]
      · rw [eq7.2.2 (gp11 κ ρ₀ R) 3 3 (κ / (2 * Real.pi)) (-ρ₀) R y (fun z => by simp [gp11_apply]) hR.le hgt]
        simp [T10rest, not_lt.2 hgt.le]
    · have e : (fun z => gp11 κ ρ₀ R z μ ν) = fun _ => (0 : ℝ) := funext fun z => by simp [gp11_apply, h]
      simp only [box6, e, pd2_zero, Finset.sum_const_zero]
      simp only [T10rest]
      have h' : ¬(μ = 3 ∧ ν = 3 ∧ rr y < R) := fun h' => h ⟨h'.1, h'.2.1⟩
      simp only [h', ↓reduceIte]; ring
  · simp only [gp11_apply, and_self, ballPot, not_le.2 hx, ↓reduceIte, ballMass]
    ring

theorem eq11a : Eq11a := by
  have hπ := Real.pi_ne_zero
  refine ⟨fun κ ρ₀ R x hx => ?_, fun A x => ?_⟩
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [prime3, gp11_apply, deSitter, delta, ballPot, not_le.2 hx, ballMass] <;> field_simp <;> ring
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [prime3, pm_apply, deSitter, delta] <;> ring

/-! ## pp. 158–159: the light rows, (12) and the rods -/

theorem eq12 : Eq12 := by
  refine ⟨fun a dx dy dz dt => ?_, fun a dx dy dz dt ha hdt hrel => ?_, by norm_num, ?_, fun a d => ?_,
    fun a ℓ L n ha hℓ hL hn => ?_, ?_⟩
  · have key : (∑ μ, ∑ ν, ((deSitter a μ ν : ℝ) : ℂ) * ![(dx : ℂ), (dy : ℂ), (dz : ℂ), Complex.I * dt] μ
        * ![(dx : ℂ), (dy : ℂ), (dz : ℂ), Complex.I * dt] ν)
        = ((-((1 + a) * (dx ^ 2 + dy ^ 2 + dz ^ 2) - (1 - a) * dt ^ 2) : ℝ) : ℂ) := by
      simp [deSitter, Matrix.diagonal_apply, Fin.sum_univ_four]
      linear_combination ((a : ℂ) - 1) * (dt : ℂ) ^ 2 * Complex.I_sq
    rw [key, Complex.ofReal_eq_zero, neg_eq_zero]
  · arith_congr
    have h1 : (1 + a) ≠ 0 := by linarith
    rw [div_eq_div_iff (pow_ne_zero 2 hdt) h1]
    linear_combination hrel
  · have hf : HasDerivAt (fun a : ℝ => (1 - a) / (1 + a)) (-2) 0 := by
      have := ((hasDerivAt_id' (x := (0 : ℝ))).const_sub 1).div ((hasDerivAt_id' (x := (0 : ℝ))).const_add 1)
        (by norm_num)
      exact this.congr_deriv (by norm_num)
    exact (hf.sqrt (by norm_num)).congr_deriv (by norm_num)
  · simp [deSitter, Matrix.diagonal_apply, Fin.sum_univ_three]; ring
  · have hs : ∑ i, (L * n i) ^ 2 = L ^ 2 := by simp only [mul_pow, ← Finset.mul_sum, hn, mul_one]
    rw [hs]
    have hpos : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.2 (by linarith)
    have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
    rw [eq_div_iff hpos.ne', ← sq_eq_sq₀ (mul_nonneg hL hpos.le) hℓ, mul_pow, hsq]
    constructor <;> intro h <;> linarith
  · have h1 : HasDerivAt (fun a : ℝ => 1 + a) 1 0 := (hasDerivAt_id' (x := (0 : ℝ))).const_add 1
    have h3 := (h1.sqrt (by norm_num)).inv (by norm_num)
    simp only [one_div]
    exact h3.congr_deriv (by norm_num)

/-! ## p. 159: (13) -/

theorem t9_pm (A κ : ℝ) {x : Pt} (hx : rr x ≠ 0) (μ σ : Fin 4) :
    t9 (pm A) κ μ σ x = (1 / 2 * (A * xs x μ / rr x ^ 3) * (A * xs x σ / rr x ^ 3)
      - 1 / 4 * delta μ σ * (A ^ 2 / rr x ^ 4)) / (4 * κ) := by
  have hpt : ∀ c, pd (trp (pm A)) c x = -(A * xs x c / rr x ^ 3) := fun c => by
    rw [trp_pm]; exact pd_A_div_rr A hx c
  have hsq := rr_sq x
  simp only [t9, pd_pm A hx, hpt]
  simp [Fin.sum_univ_four, xs]
  field_simp
  simp only [hsq]
  ring

theorem eq13 : Eq13 := by
  intro κ M x hκ hx
  have hπ := Real.pi_ne_zero
  refine ⟨fun μ σ hμ hσ => ?_, fun k hk => ⟨?_, ?_⟩, ?_⟩
  · rw [t9_pm _ _ hx]
    simp [xs, hμ, hσ]
    field_simp
    ring
  · rw [t9_pm _ _ hx]; simp [xs, delta, hk]
  · rw [t9_pm _ _ hx]; simp [xs, delta, Ne.symm hk]
  · rw [t9_pm _ _ hx]; simp [xs, delta]; field_simp; ring

/-! ## (8), (9) and the footnote: the derivative of the bracket of p. 157 -/

section Bracket

variable {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}

theorem cd2_trp (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) : ContDiffAt ℝ 2 (trp γ') y := by
  show ContDiffAt ℝ 2 (fun z => ∑ α, γ' z α α) y
  exact ContDiffAt.sum fun α _ => hC α α

theorem pd_trp (hd : ∀ a b, DifferentiableAt ℝ (fun z => γ' z a b) y) (c : Fin 4) :
    pd (trp γ') c y = ∑ α, pd (fun z => γ' z α α) c y := by
  show pd (fun z => ∑ α, γ' z α α) c y = _
  exact pd_sum (fun α => hd α α) c

theorem pd2_trp (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (c d : Fin 4) :
    pd2 (trp γ') c d y = ∑ α, pd2 (fun z => γ' z α α) c d y := by
  have hev : pd (trp γ') c =ᶠ[𝓝 y] fun z => ∑ α, pd (fun w => γ' w α α) c z := by
    have h' : ∀ᶠ z in 𝓝 y, ∀ α, ContDiffAt ℝ 2 (fun w => γ' w α α) z :=
      Filter.eventually_all.2 fun α => ev_cd2 (hC α α)
    filter_upwards [h'] with z hz
    show pd (fun w => ∑ α, γ' w α α) c z = _
    exact pd_sum (fun α => (hz α).differentiableAt (by simp)) c
  show pd (pd (trp γ') c) d y = _
  rw [pd_eq_of_eventuallyEq hev d, pd_sum fun α => differentiableAt_pd (hC α α) c]
  rfl

theorem pd_prime3 (hd : ∀ a b, DifferentiableAt ℝ (fun z => γ' z a b) y) (ϱ σ μ : Fin 4) :
    pd (fun z => prime3 γ' z ϱ σ) μ y
      = pd (fun z => γ' z ϱ σ) μ y - 1 / 2 * delta ϱ σ * pd (trp γ') μ y := by
  have e : (fun z => prime3 γ' z ϱ σ) = fun z => γ' z ϱ σ - (1 / 2 * delta ϱ σ) * trp γ' z := by
    funext z; simp only [prime3, trp, of_apply]
  have ht : DifferentiableAt ℝ (trp γ') y := DifferentiableAt.fun_sum fun α _ => hd α α
  rw [e, pd_sub (hd ϱ σ) (ht.const_mul _), pd_const_mul ht]

theorem pd_mulpd {f h : Pt → ℝ} (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (a b c : Fin 4) :
    pd (fun z => pd f a z * pd h b z) c y = pd2 f a c y * pd h b y + pd f a y * pd2 h b c y := by
  rw [pd_mul (differentiableAt_pd hf a) (differentiableAt_pd hh b)]
  simp only [pd2]; ring

theorem pd_sqpd {f : Pt → ℝ} (hf : ContDiffAt ℝ 2 f y) (a c : Fin 4) :
    pd (fun z => pd f a z ^ 2) c y = 2 * pd f a y * pd2 f a c y := by
  rw [Einstein1915.Nov18.pd_pow_fun (differentiableAt_pd hf a) 2 c]
  simp only [pd2]; norm_num

/-- The four sums of the bracket of p. 157 and of (9). -/
noncomputable def sP1 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ σ : Fin 4) (z : Pt) : ℝ :=
  ∑ α, ∑ β, pd (fun w => γ' w α β) μ z * pd (fun w => γ' w α β) σ z

noncomputable def sP2 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ σ : Fin 4) (z : Pt) : ℝ :=
  pd (trp γ') μ z * pd (trp γ') σ z

noncomputable def sP3 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt) : ℝ :=
  ∑ α, ∑ β, ∑ l, pd (fun w => γ' w α β) l z ^ 2

noncomputable def sP4 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt) : ℝ := ∑ l, pd (trp γ') l z ^ 2

theorem diff_sP1 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (μ σ : Fin 4) :
    DifferentiableAt ℝ (sP1 γ' μ σ) y := by
  show DifferentiableAt ℝ (fun z => ∑ α, ∑ β, pd (fun w => γ' w α β) μ z * pd (fun w => γ' w α β) σ z) y
  exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
    (differentiableAt_pd (hC α β) μ).fun_mul (differentiableAt_pd (hC α β) σ)

theorem diff_sP2 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (μ σ : Fin 4) :
    DifferentiableAt ℝ (sP2 γ' μ σ) y := by
  show DifferentiableAt ℝ (fun z => pd (trp γ') μ z * pd (trp γ') σ z) y
  exact (differentiableAt_pd (cd2_trp hC) μ).fun_mul (differentiableAt_pd (cd2_trp hC) σ)

theorem diff_sP3 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) : DifferentiableAt ℝ (sP3 γ') y := by
  show DifferentiableAt ℝ (fun z => ∑ α, ∑ β, ∑ l, pd (fun w => γ' w α β) l z ^ 2) y
  exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ => DifferentiableAt.fun_sum fun l _ =>
    (differentiableAt_pd (hC α β) l).fun_pow 2

theorem diff_sP4 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) : DifferentiableAt ℝ (sP4 γ') y := by
  show DifferentiableAt ℝ (fun z => ∑ l, pd (trp γ') l z ^ 2) y
  exact DifferentiableAt.fun_sum fun l _ => (differentiableAt_pd (cd2_trp hC) l).fun_pow 2

theorem pd_sP1 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (μ σ c : Fin 4) :
    pd (sP1 γ' μ σ) c y = ∑ α, ∑ β, (pd2 (fun w => γ' w α β) μ c y * pd (fun w => γ' w α β) σ y
      + pd (fun w => γ' w α β) μ y * pd2 (fun w => γ' w α β) σ c y) := by
  show pd (fun z => ∑ α, ∑ β, pd (fun w => γ' w α β) μ z * pd (fun w => γ' w α β) σ z) c y = _
  rw [pd_sum fun α => DifferentiableAt.fun_sum fun β _ =>
    (differentiableAt_pd (hC α β) μ).fun_mul (differentiableAt_pd (hC α β) σ)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pd_sum fun β => (differentiableAt_pd (hC α β) μ).fun_mul (differentiableAt_pd (hC α β) σ)]
  exact Finset.sum_congr rfl fun β _ => pd_mulpd (hC α β) (hC α β) μ σ c

theorem pd_sP2 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (μ σ c : Fin 4) :
    pd (sP2 γ' μ σ) c y
      = pd2 (trp γ') μ c y * pd (trp γ') σ y + pd (trp γ') μ y * pd2 (trp γ') σ c y :=
  pd_mulpd (cd2_trp hC) (cd2_trp hC) μ σ c

theorem pd_sP3 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (c : Fin 4) :
    pd (sP3 γ') c y = ∑ α, ∑ β, ∑ l, 2 * pd (fun w => γ' w α β) l y * pd2 (fun w => γ' w α β) l c y := by
  show pd (fun z => ∑ α, ∑ β, ∑ l, pd (fun w => γ' w α β) l z ^ 2) c y = _
  rw [pd_sum fun α => DifferentiableAt.fun_sum fun β _ => DifferentiableAt.fun_sum fun l _ =>
    (differentiableAt_pd (hC α β) l).fun_pow 2]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pd_sum fun β => DifferentiableAt.fun_sum fun l _ => (differentiableAt_pd (hC α β) l).fun_pow 2]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [pd_sum fun l => (differentiableAt_pd (hC α β) l).fun_pow 2]
  exact Finset.sum_congr rfl fun l _ => pd_sqpd (hC α β) l c

theorem pd_sP4 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (c : Fin 4) :
    pd (sP4 γ') c y = ∑ l, 2 * pd (trp γ') l y * pd2 (trp γ') l c y := by
  show pd (fun z => ∑ l, pd (trp γ') l z ^ 2) c y = _
  rw [pd_sum fun l => (differentiableAt_pd (cd2_trp hC) l).fun_pow 2]
  exact Finset.sum_congr rfl fun l _ => pd_sqpd (cd2_trp hC) l c

theorem pd_lin4 {f1 f2 f3 f4 : Pt → ℝ} (h1 : DifferentiableAt ℝ f1 y) (h2 : DifferentiableAt ℝ f2 y)
    (h3 : DifferentiableAt ℝ f3 y) (h4 : DifferentiableAt ℝ f4 y) (a b c d : ℝ) (e : Fin 4) :
    pd (fun z => a * (f1 z - b * f2 z) - c * (f3 z - d * f4 z)) e y
      = a * (pd f1 e y - b * pd f2 e y) - c * (pd f3 e y - d * pd f4 e y) := by
  have h12 : DifferentiableAt ℝ (fun z => f1 z - b * f2 z) y := h1.fun_sub (h2.const_mul b)
  have h34 : DifferentiableAt ℝ (fun z => f3 z - d * f4 z) y := h3.fun_sub (h4.const_mul d)
  rw [pd_sub (h12.const_mul a) (h34.const_mul c), pd_const_mul h12, pd_const_mul h34, pd_sub h1 (h2.const_mul b),
    pd_sub h3 (h4.const_mul d), pd_const_mul h2, pd_const_mul h4]

theorem brk157_fun (κ : ℝ) (μ σ : Fin 4) : brk157 γ' κ μ σ = fun z =>
    1 / (4 * κ) * (sP1 γ' μ σ z - 1 / 2 * sP2 γ' μ σ z)
      - 1 / (8 * κ) * delta μ σ * (sP3 γ' z - 1 / 2 * sP4 γ' z) := by
  funext z; simp only [brk157, sP1, sP2, sP3, sP4]; ring

theorem brk157lit_fun (κ : ℝ) (l μ σ : Fin 4) : brk157lit γ' κ l μ σ = fun z =>
    1 / (4 * κ) * (sP1 γ' μ σ z - 1 / 2 * sP2 γ' μ σ z)
      - 1 / (8 * κ) * delta μ σ * (sP3 γ' z - 1 / 2 * pd (trp γ') l z ^ 2) := by
  funext z; simp only [brk157lit, sP1, sP2, sP3]; ring

theorem t9err_fun (κ : ℝ) (μ σ : Fin 4) : t9err γ' κ μ σ = fun z =>
    1 / (4 * κ) * (sP1 γ' μ σ z - 0 * sP1 γ' μ σ z) - 1 / (8 * κ) * delta μ σ * (sP3 γ' z - 0 * sP3 γ' z) := by
  funext z; simp only [t9err, sP1, sP3]; ring

theorem pd_brk157 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (κ : ℝ) (μ σ c : Fin 4) :
    pd (brk157 γ' κ μ σ) c y = 1 / (4 * κ) * (pd (sP1 γ' μ σ) c y - 1 / 2 * pd (sP2 γ' μ σ) c y)
      - 1 / (8 * κ) * delta μ σ * (pd (sP3 γ') c y - 1 / 2 * pd (sP4 γ') c y) := by
  rw [brk157_fun]; exact pd_lin4 (diff_sP1 hC μ σ) (diff_sP2 hC μ σ) (diff_sP3 hC) (diff_sP4 hC) _ _ _ _ c

theorem pd_brk157lit (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (κ : ℝ) (l μ σ c : Fin 4) :
    pd (brk157lit γ' κ l μ σ) c y = 1 / (4 * κ) * (pd (sP1 γ' μ σ) c y - 1 / 2 * pd (sP2 γ' μ σ) c y)
      - 1 / (8 * κ) * delta μ σ * (pd (sP3 γ') c y - 1 / 2 * (2 * pd (trp γ') l y * pd2 (trp γ') l c y)) := by
  rw [brk157lit_fun, pd_lin4 (diff_sP1 hC μ σ) (diff_sP2 hC μ σ) (diff_sP3 hC)
    ((differentiableAt_pd (cd2_trp hC) l).fun_pow 2) _ _ _ _ c, pd_sqpd (cd2_trp hC) l c]

theorem pd_t9err (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (κ : ℝ) (μ σ c : Fin 4) :
    pd (t9err γ' κ μ σ) c y = 1 / (4 * κ) * (pd (sP1 γ' μ σ) c y - 0 * pd (sP1 γ' μ σ) c y)
      - 1 / (8 * κ) * delta μ σ * (pd (sP3 γ') c y - 0 * pd (sP3 γ') c y) := by
  rw [t9err_fun]; exact pd_lin4 (diff_sP1 hC μ σ) (diff_sP1 hC μ σ) (diff_sP3 hC) (diff_sP3 hC) _ _ _ _ c

end Bracket

/-! ## (8) and (9) -/

theorem fin4_cases (μ : Fin 4) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem eq8_i {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y)
    (κ : ℝ) (hκ : κ ≠ 0) (T : Fin 4 → Fin 4 → Pt → ℝ) (hT : ∀ ϱ σ, box6 γ' ϱ σ y = 2 * κ * T ϱ σ y) (μ : Fin 4) :
    rhs8 (prime3 γ') T μ y = ∑ σ, pd (brk157 γ' κ μ σ) σ y := by
  have hd : ∀ a b, DifferentiableAt ℝ (fun z => γ' z a b) y := fun a b => (hC a b).differentiableAt (by simp)
  have hTv : ∀ ϱ σ, T ϱ σ y = (∑ α, pd2 (fun z => γ' z ϱ σ) α α y) / (2 * κ) := fun ϱ σ => by
    have h := hT ϱ σ; simp only [box6] at h; rw [h]; field_simp
  have s10 := fun a b => pd2_comm (hC a b) 1 0
  have s20 := fun a b => pd2_comm (hC a b) 2 0
  have s21 := fun a b => pd2_comm (hC a b) 2 1
  have s30 := fun a b => pd2_comm (hC a b) 3 0
  have s31 := fun a b => pd2_comm (hC a b) 3 1
  have s32 := fun a b => pd2_comm (hC a b) 3 2
  simp only [rhs8, pd_prime3 hd, hTv, pd_brk157 hC, pd_sP1 hC, pd_sP2 hC, pd_sP3 hC, pd_sP4 hC, pd2_trp hC, pd_trp hd]
  rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, delta, of_apply, Fin.reduceEq, ↓reduceIte, Fin.isValue, s10, s20, s21, s30, s31,
      s32] <;>
    ring

theorem lit_sub {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y)
    (κ : ℝ) (l μ : Fin 4) :
    ∑ σ, pd (brk157lit γ' κ l μ σ) σ y = ∑ σ, pd (brk157 γ' κ μ σ) σ y
      - 1 / (16 * κ) * (∑ k, 2 * pd (trp γ') k y * pd2 (trp γ') k μ y
        - 2 * pd (trp γ') l y * pd2 (trp γ') l μ y) := by
  simp only [pd_brk157lit hC, pd_brk157 hC, pd_sP4 hC]
  rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, delta, of_apply, Fin.reduceEq, ↓reduceIte, Fin.isValue] <;> ring

theorem hW157_apply (z : Pt) (a b : Fin 4) :
    hW157 z a b = if a = 0 ∧ b = 0 then z 0 ^ 2 + z 1 ^ 2 else 0 := rfl

theorem pd2_sqi (i c d : Fin 4) (y : Pt) : pd2 (fun z : Pt => z i ^ 2) c d y = if i = c ∧ i = d then 2 else 0 := by
  show pd (pd (fun z : Pt => z i ^ 2) c) d y = _
  have e : pd (fun z : Pt => z i ^ 2) c = fun z => (if i = c then 2 else 0) * z i := by
    funext z; rw [pd_sq_coord]; split_ifs <;> ring
  rw [e, pd_cmul, pd_coord']
  by_cases hc : i = c <;> by_cases hd : i = d <;> simp [hc, hd]

theorem pd_q (k : Fin 4) (z : Pt) :
    pd (fun z : Pt => z 0 ^ 2 + z 1 ^ 2) k z = (if (0 : Fin 4) = k then 2 * z 0 else 0)
      + (if (1 : Fin 4) = k then 2 * z 1 else 0) := by
  rw [pd_add (by fun_prop) (by fun_prop), pd_sq_coord, pd_sq_coord]

theorem pd2_q (c d : Fin 4) (y : Pt) :
    pd2 (fun z : Pt => z 0 ^ 2 + z 1 ^ 2) c d y
      = (if (0 : Fin 4) = c ∧ (0 : Fin 4) = d then 2 else 0)
        + (if (1 : Fin 4) = c ∧ (1 : Fin 4) = d then 2 else 0) := by
  have e : pd (fun z : Pt => z 0 ^ 2 + z 1 ^ 2) c = fun z => pd (fun z : Pt => z 0 ^ 2) c z
      + pd (fun z : Pt => z 1 ^ 2) c z := funext fun z => pd_add (by fun_prop) (by fun_prop) c
  have h0 : ContDiffAt ℝ 2 (fun z : Pt => z 0 ^ 2) y := by fun_prop
  have h1 : ContDiffAt ℝ 2 (fun z : Pt => z 1 ^ 2) y := by fun_prop
  show pd (pd (fun z : Pt => z 0 ^ 2 + z 1 ^ 2) c) d y = _
  rw [e, pd_add (differentiableAt_pd h0 c) (differentiableAt_pd h1 c)]
  exact congrArg₂ (· + ·) (pd2_sqi 0 c d y) (pd2_sqi 1 c d y)

theorem cd2_hW157 (y : Pt) (a b : Fin 4) : ContDiffAt ℝ 2 (fun z => hW157 z a b) y := by
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    have e : (fun z => hW157 z 0 0) = fun z : Pt => z 0 ^ 2 + z 1 ^ 2 := funext fun z => by simp [hW157_apply]
    rw [e]; fun_prop
  · have e : (fun z => hW157 z a b) = fun _ => (0 : ℝ) := funext fun z => by simp only [hW157_apply, h, ↓reduceIte]
    rw [e]; exact contDiffAt_const

theorem box6_hW157 (κ : ℝ) (hκ : κ ≠ 0) (ϱ σ : Fin 4) (y : Pt) : box6 hW157 ϱ σ y = 2 * κ * TW157 κ ϱ σ y := by
  by_cases h : ϱ = 0 ∧ σ = 0
  · obtain ⟨rfl, rfl⟩ := h
    have e : (fun z => hW157 z 0 0) = fun z : Pt => z 0 ^ 2 + z 1 ^ 2 := funext fun z => by simp [hW157_apply]
    simp only [box6, e, pd2_q, Fin.sum_univ_four, TW157]
    simp
    field_simp
    norm_num
  · have e : (fun z => hW157 z ϱ σ) = fun _ => (0 : ℝ) := funext fun z => by simp only [hW157_apply, h, ↓reduceIte]
    simp only [box6, e, pd2_zero, Finset.sum_const_zero, TW157, h, ↓reduceIte, mul_zero]

theorem trp_hW157 : trp hW157 = fun z : Pt => z 0 ^ 2 + z 1 ^ 2 := by
  funext z; simp [trp, hW157_apply]

theorem eq8_iii (κ : ℝ) (hκ : κ ≠ 0) (l : Fin 4) : ∃ μ : Fin 4,
    rhs8 (prime3 hW157) (TW157 κ) μ ![1, 1, 0, 0] ≠ ∑ σ, pd (brk157lit hW157 κ l μ σ) σ ![1, 1, 0, 0] := by
  have hC := cd2_hW157 ![1, 1, 0, 0]
  have hT : ∀ ϱ σ, box6 hW157 ϱ σ ![1, 1, 0, 0] = 2 * κ * TW157 κ ϱ σ ![1, 1, 0, 0] := fun ϱ σ =>
    box6_hW157 κ hκ ϱ σ _
  have key : ∀ μ, rhs8 (prime3 hW157) (TW157 κ) μ ![1, 1, 0, 0]
      - ∑ σ, pd (brk157lit hW157 κ l μ σ) σ ![1, 1, 0, 0]
      = 1 / (16 * κ) * (∑ k, 2 * pd (trp hW157) k ![1, 1, 0, 0] * pd2 (trp hW157) k μ ![1, 1, 0, 0]
        - 2 * pd (trp hW157) l ![1, 1, 0, 0] * pd2 (trp hW157) l μ ![1, 1, 0, 0]) := fun μ => by
    rw [lit_sub hC, eq8_i hC κ hκ (TW157 κ) hT μ]; ring
  rcases fin4_cases l with rfl | rfl | rfl | rfl
  · refine ⟨1, fun h => ?_⟩
    have := key 1
    rw [h, sub_self, trp_hW157] at this
    simp only [pd_q, pd2_q, Fin.sum_univ_four] at this
    norm_num at this
    exact hκ this
  all_goals
    refine ⟨0, fun h => ?_⟩
    have := key 0
    rw [h, sub_self, trp_hW157] at this
    simp only [pd_q, pd2_q, Fin.sum_univ_four] at this
    norm_num at this
    exact hκ this

theorem eq8 : Eq8 :=
  ⟨fun γ' y hC κ hκ T hT μ => eq8_i hC κ hκ T hT μ, fun γ' κ μ σ y => by simp only [brk157, t9]; ring,
    fun κ hκ => ⟨fun ϱ σ y => box6_hW157 κ hκ ϱ σ y, fun l => eq8_iii κ hκ l⟩⟩

/-! ## The footnote of p. 157 -/

theorem eqFn_i {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hd : ∀ a b, DifferentiableAt ℝ (fun z => γ' z a b) y)
    (T : Fin 4 → Fin 4 → Pt → ℝ) (μ : Fin 4) :
    rhs8 γ' T μ y - rhs8 (prime3 γ') T μ y = 1 / 4 * pd (trp γ') μ y * ∑ ϱ, T ϱ ϱ y := by
  simp only [rhs8, pd_prime3 hd, Fin.sum_univ_four, delta, of_apply, Fin.reduceEq, ↓reduceIte, Fin.isValue]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem eqFn_iii {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y)
    (κ : ℝ) (hκ : κ ≠ 0) (T : Fin 4 → Fin 4 → Pt → ℝ) (hT : ∀ ϱ σ, box6 γ' ϱ σ y = 2 * κ * T ϱ σ y) (μ : Fin 4) :
    rhs8 γ' T μ y = ∑ σ, pd (t9err γ' κ μ σ) σ y := by
  have hTv : ∀ ϱ σ, T ϱ σ y = (∑ α, pd2 (fun z => γ' z ϱ σ) α α y) / (2 * κ) := fun ϱ σ => by
    have h := hT ϱ σ; simp only [box6] at h; rw [h]; field_simp
  have s10 := fun a b => pd2_comm (hC a b) 1 0
  have s20 := fun a b => pd2_comm (hC a b) 2 0
  have s21 := fun a b => pd2_comm (hC a b) 2 1
  have s30 := fun a b => pd2_comm (hC a b) 3 0
  have s31 := fun a b => pd2_comm (hC a b) 3 1
  have s32 := fun a b => pd2_comm (hC a b) 3 2
  simp only [rhs8, hTv, pd_t9err hC, pd_sP1 hC, pd_sP3 hC]
  rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, delta, of_apply, Fin.reduceEq, ↓reduceIte, Fin.isValue, s10, s20, s21, s30, s31,
      s32] <;>
    ring

theorem h44Sq_apply (z : Pt) (a b : Fin 4) : h44Sq z a b = if a = 3 ∧ b = 3 then z 0 ^ 2 else 0 := rfl

theorem eqFn157 : EqFn157 := by
  refine ⟨fun γ' y hd T μ => eqFn_i hd T μ, fun κ hκ => ⟨fun μ y => ?_, fun μ ν y => ?_, fun y => ?_⟩,
    fun γ' y hC κ hκ T hT μ => eqFn_iii hC κ hκ T hT μ⟩
  · simp only [div5, Fin.sum_univ_four]
    fin_cases μ <;> simp [h44Sq_apply, pd_const, pd_sq_coord]
  · by_cases h : μ = 3 ∧ ν = 3
    · obtain ⟨rfl, rfl⟩ := h
      have e : (fun z => h44Sq z 3 3) = fun z : Pt => z 0 ^ 2 := funext fun z => by simp [h44Sq_apply]
      simp only [box6, e, pd2_sqi, Fin.sum_univ_four, T44c]
      simp
      field_simp
    · have e : (fun z => h44Sq z μ ν) = fun _ => (0 : ℝ) := funext fun z => by
        simp only [h44Sq_apply, h, ↓reduceIte]
      simp only [box6, e, pd2_zero, Finset.sum_const_zero, T44c, h, ↓reduceIte, mul_zero]
  · have hd : ∀ a b, DifferentiableAt ℝ (fun z => h44Sq z a b) y := fun a b => by
      by_cases h : a = 3 ∧ b = 3
      · obtain ⟨rfl, rfl⟩ := h
        have e : (fun z => h44Sq z 3 3) = fun z : Pt => z 0 ^ 2 := funext fun z => by simp [h44Sq_apply]
        rw [e]; fun_prop
      · have e : (fun z => h44Sq z a b) = fun _ => (0 : ℝ) := funext fun z => by
          simp only [h44Sq_apply, h, ↓reduceIte]
        rw [e]; exact differentiableAt_const _
    rw [eqFn_i hd]
    have et : trp h44Sq = fun z : Pt => z 0 ^ 2 := funext fun z => by simp [trp, h44Sq_apply]
    rw [et, pd_sq_coord]
    simp [T44c]
    field_simp
    ring

/-! ## p. 159: the formula ϰt_σ^α -/

theorem eq159_i (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α σ : Fin 4) (y : Pt) : kt159 g α σ y = rhs50 g α σ y := by
  have h1 : ∑ μ, ∑ ν, ∑ l, ∑ β, gup (g y) μ ν * chr23 g μ l β y * chr23 g ν β l y = H47a g y := by
    unfold H47a
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Gam45]; ring
  have h2 : ∑ μ, ∑ ν, ∑ l, gup (g y) μ ν * chr23 g μ l α y * chr23 g ν σ l y
      = ∑ μ, ∑ ν, ∑ β, gup (g y) μ ν * Gam45 g μ β α y * Gam45 g ν σ β y := by
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Gam45]; ring
  simp only [kt159, rhs50, h1, h2, delta, of_apply]

section Factor

variable {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt}

/-- {μν, τ} of η + p h at x, divided by p. -/
noncomputable def CC (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (p : ℝ) (μ ν τ : Fin 4) : ℝ :=
  ∑ α, gup (eta4 + p • h x) τ α * br h μ ν α x

/-- ϰt_σ^α of p. 159 for η + p h at x, divided by p². -/
noncomputable def KQ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (a s : Fin 4) (p : ℝ) : ℝ :=
  1 / 2 * delta a s * ∑ μ, ∑ ν, ∑ l, ∑ β, gup (eta4 + p • h x) μ ν * CC h x p μ l β * CC h x p ν β l
    - ∑ μ, ∑ ν, ∑ l, gup (eta4 + p • h x) μ ν * CC h x p μ l a * CC h x p ν s l

theorem pd_fam (hh : ∀ a b, DifferentiableAt ℝ (fun z => h z a b) x) (p : ℝ) (a b c : Fin 4) :
    pd (fun z => (eta4 + p • h z) a b) c x = p * pd (fun z => h z a b) c x := by
  have e : (fun z => (eta4 + p • h z) a b) = fun z => eta4 a b + p * h z a b :=
    funext fun z => by simp [Matrix.add_apply]
  rw [e, pd_add (differentiableAt_const _) ((hh a b).const_mul p), pd_const, pd_const_mul (hh a b)]; ring

theorem chr23_fam (hh : ∀ a b, DifferentiableAt ℝ (fun z => h z a b) x) (p : ℝ) (μ ν τ : Fin 4) :
    chr23 (fun z => eta4 + p • h z) μ ν τ x = p * CC h x p μ ν τ := by
  simp only [chr23, br, pd_fam hh, CC, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem kt159_fam (hh : ∀ a b, DifferentiableAt ℝ (fun z => h z a b) x) (p : ℝ) (a s : Fin 4) :
    kt159 (fun z => eta4 + p • h z) a s x = p ^ 2 * KQ h x a s p := by
  have e : ∀ g A B : ℝ, g * (p * A) * (p * B) = p ^ 2 * (g * A * B) := fun _ _ _ => by ring
  simp only [kt159, chr23_fam hh, e, ← Finset.mul_sum, KQ]
  ring

theorem gup_cont (i j : Fin 4) : ContinuousAt (fun p : ℝ => gup (eta4 + p • h x) i j) 0 := by
  simp only [gup_eq, Matrix.transpose_apply]
  have hF : ∀ i j, ContDiffAt ℝ 0 (fun p : ℝ => (eta4 + p • h x) i j) 0 := fun i j => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hd : (eta4 + (0 : ℝ) • h x).det ≠ 0 := by
    simp [eta4, Matrix.det_diagonal, Fin.prod_univ_four]
  exact (contDiffAt_inv4 hF hd j i).continuousAt

theorem CC_cont (μ ν τ : Fin 4) : ContinuousAt (fun p => CC h x p μ ν τ) 0 :=
  contAt_sum _ fun α => (gup_cont τ α).mul continuousAt_const

theorem KQ_cont (a s : Fin 4) : ContinuousAt (KQ h x a s) 0 := by
  refine (continuousAt_const.mul (contAt_sum _ fun μ => contAt_sum _ fun ν => contAt_sum _ fun l =>
    contAt_sum _ fun β => ?_)).sub (contAt_sum _ fun μ => contAt_sum _ fun ν => contAt_sum _ fun l => ?_)
  · exact ((gup_cont μ ν).mul (CC_cont μ l β)).mul (CC_cont ν β l)
  · exact ((gup_cont μ ν).mul (CC_cont μ l a)).mul (CC_cont ν s l)

theorem tendsto_fam (hh : ∀ a b, DifferentiableAt ℝ (fun z => h z a b) x) (a s : Fin 4) :
    Tendsto (fun p => kt159 (fun z => eta4 + p • h z) a s x / p ^ 2) (𝓝[≠] 0) (𝓝 (KQ h x a s 0)) := by
  refine ((KQ_cont a s).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [kt159_fam hh, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp)]

/-- The diagonal of η = diag(−1, −1, −1, 1). -/
def E4 (i : Fin 4) : ℝ := if i = 3 then 1 else -1

theorem gup_fam0 (i j : Fin 4) : gup (eta4 + (0 : ℝ) • h x) i j = if i = j then E4 i else 0 := by
  rw [zero_smul, add_zero, gup_eq, eta4_inv]
  fin_cases i <;> fin_cases j <;> simp [eta4, E4]

theorem CC0 (μ ν τ : Fin 4) : CC h x 0 μ ν τ = E4 τ * br h μ ν τ x := by
  simp only [CC, gup_fam0, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end Factor

/-! ## p. 159: the field of 1916 and (11a) in real time -/

theorem rr_pows (x : Pt) : rr x ^ 4 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 ∧ rr x ^ 6 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3
    ∧ rr x ^ 8 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 4 ∧ rr x ^ 10 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 5
    ∧ rr x ^ 12 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 6 ∧ rr x ^ 14 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 7
    ∧ rr x ^ 16 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 8 := by
  have hsq := rr_sq x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hsq] <;> ring

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- The second-order coefficient of p. 159's formula for the field of 1916 is 0 in every component. -/
theorem KQ_h4 {x : Pt} (hx : rr x ≠ 0) (a s : Fin 4) : KQ h4 x a s 0 = 0 := by
  obtain ⟨p4, p6, p8, p10, p12, p14, p16⟩ := rr_pows x
  have hsq := rr_sq x
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;> rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
  · simp only [KQ, CC0, gup_fam0, br, pd_h4 hx]
    simp [Dh, ee, tt, xs, E4, delta, Fin.sum_univ_four]
    try field_simp
    try simp only [p4, p6, p8, p10, p12, p14, p16, hsq]
    try ring

/-- (11a) in real time as η + q h: h = diag(−1/r, −1/r, −1/r, −1/r). -/
noncomputable def hDS (z : Pt) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => if a = b then -1 / rr z else 0

theorem gDS_eq (q : ℝ) (z : Pt) : gDS q z = eta4 + q • hDS z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gDS, eta4, hDS] <;> ring

theorem pd_hDS {x : Pt} (hx : rr x ≠ 0) (a b c : Fin 4) :
    pd (fun z => hDS z a b) c x = if a = b then -(-1 * xs x c / rr x ^ 3) else 0 := by
  by_cases hab : a = b
  · simp only [hDS, of_apply, hab, ↓reduceIte]; exact pd_A_div_rr (-1) hx c
  · simp only [hDS, of_apply, hab, ↓reduceIte, pd_const]

theorem diff_hDS {x : Pt} (hx : rr x ≠ 0) (a b : Fin 4) : DifferentiableAt ℝ (fun z => hDS z a b) x := by
  by_cases hab : a = b
  · simp only [hDS, of_apply, hab, ↓reduceIte]
    exact differentiableAt_div_fun (differentiableAt_const _)
      ((contDiffAt_rr hx).differentiableAt (by norm_num)) hx
  · simp only [hDS, of_apply, hab, ↓reduceIte]; exact differentiableAt_const _

/-- The limit L_ασ of ϰt_σ^α/q² for (11a) in real time. -/
noncomputable def LDS (x : Pt) (a s : Fin 4) : ℝ :=
  if a ≠ 3 ∧ s ≠ 3 then -(1 / 2) * (x a * x s / rr x ^ 6 - 1 / 2 * delta a s * (1 / rr x ^ 4))
  else if a = 3 ∧ s = 3 then 1 / (4 * rr x ^ 4) else 0

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem KQ_hDS {x : Pt} (hx : rr x ≠ 0) (a s : Fin 4) : KQ hDS x a s 0 = LDS x a s := by
  obtain ⟨p4, p6, p8, p10, p12, p14, p16⟩ := rr_pows x
  have hsq := rr_sq x
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;> rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
  · simp only [KQ, CC0, gup_fam0, br, pd_hDS hx, LDS]
    simp [xs, E4, delta, Fin.sum_univ_four]
    try field_simp
    try simp only [p4, p6, p8, p10, p12, p14, p16, hsq]
    try ring

theorem LDS_link {x : Pt} (hx : rr x ≠ 0) (κ M : ℝ) (hκ : κ ≠ 0) (a s : Fin 4) :
    LDS x a s * (κ * M / (4 * Real.pi)) ^ 2 = -(κ * t9 (pm (κ * M / (2 * Real.pi))) κ a s x) := by
  have hπ := Real.pi_ne_zero
  rw [t9_pm _ _ hx]
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;> rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
  · simp [LDS, xs, delta]
    try field_simp
    try ring

theorem eq159 : Eq159 := by
  have hg4 : ∀ α, g4b α = fun z => eta4 + α • h4 z := fun α => funext (g4b_eq α)
  have hgD : ∀ q, gDS q = fun z => eta4 + q • hDS z := fun q => funext (gDS_eq q)
  refine ⟨eq159_i, fun α x hx => ⟨fun μ σ hμ hσ => ?_, fun k hk => ⟨?_, ?_⟩, ?_, det_g4b α hx⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · simp only [g4b, of_apply, hμ, hσ, and_false, or_self, ↓reduceIte, delta]; ring
  · simp [g4b, hk]
  · simp [g4b, hk]
  · simp [g4b]; ring
  · have hh : ∀ a b, DifferentiableAt ℝ (fun z => h4 z a b) x := fun a b =>
      (contDiffAt_h4 hx a b).differentiableAt (by norm_num)
    refine ⟨?_, fun a s => ⟨?_, ?_⟩⟩
    · have hc : ContinuousAt (fun α : ℝ => α / rr x ^ 2) 0 := by fun_prop
      have h1 := (hasDerivAt_mul_self hc).const_add (-1)
      rw [show (fun α => (g4b α x).det) = fun α => -1 + α * (α / rr x ^ 2) from
        funext fun α => by rw [det_g4b α hx]; ring]
      exact h1.congr_deriv (by simp)
    · rw [hg4 0, kt159_fam hh]; ring
    · simp only [hg4]
      have := tendsto_fam hh a s
      rwa [KQ_h4 hx a s] at this
  · have hh : ∀ a b, DifferentiableAt ℝ (fun z => hDS z a b) x := diff_hDS hx
    have ht : ∀ a s, Tendsto (fun q => kt159 (gDS q) a s x / q ^ 2) (𝓝[≠] 0) (𝓝 (LDS x a s)) := by
      intro a s
      simp only [hgD]
      have := tendsto_fam hh a s
      rwa [KQ_hDS hx a s] at this
    refine ⟨fun a s ha hs => ?_, fun k hk => ⟨?_, ?_⟩, ?_, fun κ M hκ a s => LDS_link hx κ M hκ a s⟩
    · have := ht a s; simp only [LDS, ha, hs, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at this; exact this
    · have := ht k 3; simp only [LDS, hk, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte] at this
      exact this
    · have := ht 3 k; simp only [LDS, hk, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte] at this
      exact this
    · have := ht 3 3; simp only [LDS, ne_eq, not_true_eq_false, and_self, ↓reduceIte] at this; exact this

/-! ## Further lemmas -/

open Asymptotics
open Einstein1915.Nov18 (differentiableAt_xs pd_xs)

/-- γ = Σ_α γ_αα for γ of (3a) is −γ′ = −Σ_α γ′_αα. -/
theorem trp_prime3 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt) : ∑ α, prime3 γ' z α α = -trp γ' z := by
  simp [prime3, trp, delta, Fin.sum_univ_four]; ring

/-- p. 156, "Dieselbe ist aber bei unserer jetzigen Koordinatenwahl im allgemeinen nicht erfüllt", in general: where
(6) holds at y with ϰ ≠ 0 and γ′ is C² at y, γ = Σ_α γ_αα = 0 on a neighbourhood of y (γ of (3a)) forces
Σ_α T_αα = 0 at y. So wherever the source has a trace (for matter at rest by (10), Σ_α T_αα = T_44 = −ρ ≠ 0) the
condition g = 1 fails in first order on every neighbourhood. -/
theorem trace_forces_source {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (κ : ℝ) (hκ : κ ≠ 0) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (hT : ∀ ϱ σ, box6 γ' ϱ σ y = 2 * κ * T ϱ σ y) (h0 : ∀ᶠ z in 𝓝 y, ∑ α, prime3 γ' z α α = 0) :
    ∑ α, T α α y = 0 := by
  have hz : trp γ' =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [h0] with z hz
    have := trp_prime3 γ' z
    linarith
  have hsum : ∑ c, pd2 (trp γ') c c y = 0 := by
    simp only [pd2_congr hz, pd2_zero, Finset.sum_const_zero]
  have e : ∑ c, pd2 (trp γ') c c y = ∑ α, box6 γ' α α y := by
    simp only [pd2_trp hC, box6]
    exact Finset.sum_comm
  rw [e] at hsum
  simp only [hT, ← Finset.mul_sum] at hsum
  rcases mul_eq_zero.1 hsum with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hκ)
  · exact h

/-- `Eq12` (ii)'s premise: for −1 < a and dt ≠ 0, the light relation (1 + a)(dx² + dy² + dz²) − (1 − a) dt² = 0 has
a solution exactly when a ≤ 1; for a > 1 the clause is vacuous. -/
theorem eq12_premise_iff (a dt : ℝ) (ha : -1 < a) (hdt : dt ≠ 0) :
    (∃ dx dy dz : ℝ, (1 + a) * (dx ^ 2 + dy ^ 2 + dz ^ 2) - (1 - a) * dt ^ 2 = 0) ↔ a ≤ 1 := by
  constructor
  · rintro ⟨dx, dy, dz, h⟩
    refine le_of_not_gt fun hlt => ?_
    have h1 : 0 ≤ (1 + a) * (dx ^ 2 + dy ^ 2 + dz ^ 2) := mul_nonneg (by linarith) (by positivity)
    have h2 : 0 < (a - 1) * dt ^ 2 := mul_pos (by linarith) (by positivity)
    nlinarith
  · intro h
    have h1 : 0 < 1 + a := by linarith
    have hs : Real.sqrt ((1 - a) / (1 + a)) ^ 2 = (1 - a) / (1 + a) :=
      Real.sq_sqrt (div_nonneg (by linarith) h1.le)
    refine ⟨Real.sqrt ((1 - a) / (1 + a)) * dt, 0, 0, ?_⟩
    rw [mul_pow, hs]
    field_simp
    ring

/-- The entries of gup(η + p h(x)) are differentiable in p at 0 (the inverse through leg 29's `contDiffAt_inv4`). -/
theorem gup_diff {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (i j : Fin 4) :
    DifferentiableAt ℝ (fun p : ℝ => gup (eta4 + p • h x) i j) 0 := by
  simp only [gup_eq, Matrix.transpose_apply]
  have hF : ∀ i j, ContDiffAt ℝ 1 (fun p : ℝ => (eta4 + p • h x) i j) 0 := fun i j => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hd : (eta4 + (0 : ℝ) • h x).det ≠ 0 := by
    simp [eta4, Matrix.det_diagonal, Fin.prod_univ_four]
  exact (contDiffAt_inv4 hF hd j i).differentiableAt (by norm_num)

theorem CC_diff {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (μ ν τ : Fin 4) :
    DifferentiableAt ℝ (fun p => CC h x p μ ν τ) 0 := by
  show DifferentiableAt ℝ (fun p => ∑ α, gup (eta4 + p • h x) τ α * br h μ ν α x) 0
  exact DifferentiableAt.fun_sum fun α _ => (gup_diff τ α).mul_const _

theorem KQ_diff {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (a s : Fin 4) : DifferentiableAt ℝ (KQ h x a s) 0 := by
  show DifferentiableAt ℝ (fun p => 1 / 2 * delta a s
      * ∑ μ, ∑ ν, ∑ l, ∑ β, gup (eta4 + p • h x) μ ν * CC h x p μ l β * CC h x p ν β l
    - ∑ μ, ∑ ν, ∑ l, gup (eta4 + p • h x) μ ν * CC h x p μ l a * CC h x p ν s l) 0
  refine DifferentiableAt.fun_sub (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun μ _ =>
    DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun l _ => DifferentiableAt.fun_sum fun β _ =>
      ((gup_diff μ ν).fun_mul (CC_diff μ l β)).fun_mul (CC_diff ν β l)) _)
    (DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun l _ =>
      ((gup_diff μ ν).fun_mul (CC_diff μ l a)).fun_mul (CC_diff ν s l))

/-- For η + p h with h differentiable at x, the formula of p. 159 is O(p³) wherever its second-order coefficient
KQ(0) vanishes: ϰt_σ^α = p² KQ(p) with KQ differentiable at 0. -/
theorem kt159_bigO {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt}
    (hh : ∀ a b, DifferentiableAt ℝ (fun z => h z a b) x) (a s : Fin 4) (h0 : KQ h x a s 0 = 0) :
    (fun p : ℝ => kt159 (fun z => eta4 + p • h z) a s x) =O[𝓝 (0 : ℝ)] fun p : ℝ => p ^ 3 := by
  have hK : (fun p : ℝ => KQ h x a s p) =O[𝓝 (0 : ℝ)] fun p : ℝ => p := by
    simpa [h0] using (KQ_diff (h := h) (x := x) a s).isBigO_sub
  have e : (fun p : ℝ => kt159 (fun z => eta4 + p • h z) a s x) = fun p : ℝ => p ^ 2 * KQ h x a s p :=
    funext fun p => kt159_fam hh p a s
  rw [e]
  exact ((isBigO_refl (fun p : ℝ => p ^ 2) (𝓝 0)).mul hK).congr_right fun p => by ring

/-- p. 159, "verschwinden alle Energiekomponenten des Gravitationsfeldes, wenn man sie mittels der Formel … bis zu
der zweiten Größenordnung genau ausrechnet", in the form O(α³): for the field quoted (`g4b α`) and r ≠ 0, every
component of the formula is O(α³) as α → 0, which `Eq159` (iii)'s limit ϰt_σ^α/α² → 0 does not state by itself. -/
theorem eq159_bigO {x : Pt} (hx : rr x ≠ 0) (a s : Fin 4) :
    (fun α : ℝ => kt159 (g4b α) a s x) =O[𝓝 (0 : ℝ)] fun α : ℝ => α ^ 3 := by
  have hg4 : ∀ α, g4b α = fun z => eta4 + α • h4 z := fun α => funext (g4b_eq α)
  have hh : ∀ a b, DifferentiableAt ℝ (fun z => h4 z a b) x := fun a b =>
    (contDiffAt_h4 hx a b).differentiableAt (by norm_num)
  simp only [hg4]
  exact kt159_bigO hh a s (KQ_h4 hx a s)

/-! ### Further lemmas, continued -/

/-- `EqEnergy157` (iv) with the header's index convention (the first array index upper, as in `divT`): lowering the
upper index λ of t^λ_ϱ (`t l ϱ`) with g_λσ = −δ_λσ + εγ_λσ gives −ε² t^σ_ϱ plus a term of the third order, exactly. The
stated clause contracts the second array index instead. -/
theorem lower_first (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (t : Fin 4 → Fin 4 → ℝ) (ε : ℝ) (y : Pt) (ϱ σ : Fin 4) :
    ∑ l, ε ^ 2 * t l ϱ * gamFam γ ε y l σ = -(ε ^ 2 * t σ ϱ) + ε ^ 3 * ∑ l, t l ϱ * γ y l σ := by
  simp only [gamFam_apply, Fin.sum_univ_four]
  fin_cases σ <;> simp <;> ring

/-- For an array symmetric in its two places the stated lowering of `EqEnergy157` (iv) and `lower_first` agree. -/
theorem lower_symm (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (t : Fin 4 → Fin 4 → ℝ) (ht : ∀ a b, t a b = t b a)
    (ε : ℝ) (y : Pt) (ϱ σ : Fin 4) :
    ∑ l, ε ^ 2 * t ϱ l * gamFam γ ε y l σ = ∑ l, ε ^ 2 * t l ϱ * gamFam γ ε y l σ := by
  simp only [ht ϱ]

/-- t_μσ of (9) is symmetric in μ, σ, so for it the two lowerings agree (`lower_symm`). -/
theorem t9_symm (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (μ σ : Fin 4) (y : Pt) :
    t9 γ' κ μ σ y = t9 γ' κ σ μ y := by
  have hd : delta μ σ = delta σ μ := by simp only [delta, of_apply, eq_comm]
  have hs : ∑ α, ∑ β, pd (fun z => γ' z α β) μ y * pd (fun z => γ' z α β) σ y
      = ∑ α, ∑ β, pd (fun z => γ' z α β) σ y * pd (fun z => γ' z α β) μ y :=
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _
  simp only [t9, hd, hs]
  ring

/-- p. 156, "die Energiegleichungen — wie leicht zu schließen ist — klein von der zweiten Größenordnung", for the
third row of p. 157: along `gamFam γ` with 𝔗_ϱσ = √g · εT_ϱσ and γ differentiable at y, its right side
½ Σ_ϱσ ∂g^ϱσ/∂x_μ 𝔗_ϱσ divided by ε² tends to −(the right side of (8)) as ε → 0 (ε ≠ 0): each factor is of the
first order (`EqEnergy157` (ii), (iii)), so the product is of the second. -/
theorem energy_rhs_order2 {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hd : ∀ a b, DifferentiableAt ℝ (fun z => γ z a b) y) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ : Fin 4) :
    Tendsto (fun ε : ℝ => (1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => (gamFam γ ε z)⁻¹ ϱ σ) μ y
        * (Real.sqrt ((gamFam γ ε y).det) * (ε * T ϱ σ y))) / ε ^ 2) (𝓝[≠] 0) (𝓝 (-rhs8 γ T μ y)) := by
  have hs : ∀ (f : ℝ → ℝ) (D : ℝ), f 0 = 0 → HasDerivAt f D 0 →
      Tendsto (fun ε => ε⁻¹ * f ε) (𝓝[≠] 0) (𝓝 D) := by
    intro f D h0 hf
    simpa [h0] using hf.tendsto_slope_zero
  have hA : ∀ ϱ σ, Tendsto (fun ε : ℝ => ε⁻¹ * pd (fun z => (gamFam γ ε z)⁻¹ ϱ σ) μ y) (𝓝[≠] 0)
      (𝓝 (-pd (fun z => γ z ϱ σ) μ y)) := fun ϱ σ =>
    hs _ _ (eqEnergy157.2.1 γ y hd ϱ σ μ).1 (eqEnergy157.2.1 γ y hd ϱ σ μ).2
  have hB : ∀ ϱ σ, Tendsto (fun ε : ℝ => ε⁻¹ * (Real.sqrt ((gamFam γ ε y).det) * (ε * T ϱ σ y))) (𝓝[≠] 0)
      (𝓝 (T ϱ σ y)) := fun ϱ σ => hs _ _ (by simp) (eqEnergy157.2.2.1 γ T y ϱ σ)
  have hL := (tendsto_finsetSum Finset.univ fun ϱ _ => tendsto_finsetSum Finset.univ fun σ _ =>
    (hA ϱ σ).mul (hB ϱ σ)).const_mul (1 / 2 : ℝ)
  have e : (fun ε : ℝ => (1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => (gamFam γ ε z)⁻¹ ϱ σ) μ y
        * (Real.sqrt ((gamFam γ ε y).det) * (ε * T ϱ σ y))) / ε ^ 2) = fun ε => 1 / 2 * ∑ ϱ, ∑ σ,
        (ε⁻¹ * pd (fun z => (gamFam γ ε z)⁻¹ ϱ σ) μ y)
          * (ε⁻¹ * (Real.sqrt ((gamFam γ ε y).det) * (ε * T ϱ σ y))) := by
    funext ε
    rw [mul_div_assoc, Finset.sum_div]
    arith_congr
    refine Finset.sum_congr rfl fun ϱ _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [e]
  convert hL using 2
  simp only [rhs8, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- x₄ = it carried into a real array: Jᵀ g J over ℂ with J = diag(1, 1, 1, i). -/
noncomputable def toImag (g : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Matrix.diagonal ![1, 1, 1, Complex.I])ᵀ * g.map Complex.ofRealHom * Matrix.diagonal ![1, 1, 1, Complex.I]

theorem toImag_apply (g : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    toImag g a b = ![1, 1, 1, Complex.I] a * ((g a b : ℝ) : ℂ) * ![1, 1, 1, Complex.I] b := by
  simp [toImag, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem det_toImag (g : Matrix (Fin 4) (Fin 4) ℝ) : (toImag g).det = -((g.det : ℝ) : ℂ) := by
  have h : (g.map Complex.ofRealHom).det = ((g.det : ℝ) : ℂ) := (RingHom.map_det Complex.ofRealHom g).symm
  simp only [toImag, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_four, h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_mul]
  linear_combination ((g.det : ℝ) : ℂ) * Complex.I_mul_I

/-- p. 159, the field quoted, in the paper's own convention x₄ = it (§ 1): J = diag(1, 1, 1, i) carries `g4b α`
into g_44 = −1 + α/r, the spatial entries unchanged, with determinant 1 − α²/r²: |g| = 1 holds in first order in that
convention. As printed (g_44 = 1 − ϰM/4πr, |g| = −(1 − α²/r²)) the field is in the real time of 1916, while (11a) on
p. 158 has −1 + ϰM/4πr in the imaginary time of 1918. -/
theorem g4b_imag (α : ℝ) {x : Pt} (hx : rr x ≠ 0) :
    toImag (g4b α x) 3 3 = ((-1 + α / rr x : ℝ) : ℂ)
    ∧ (∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → toImag (g4b α x) i j = ((g4b α x i j : ℝ) : ℂ))
    ∧ (toImag (g4b α x)).det = ((1 - α ^ 2 / rr x ^ 2 : ℝ) : ℂ) := by
  obtain ⟨-, -, h33, hdet⟩ := eq159.2.1 α x hx
  refine ⟨?_, fun i j hi hj => ?_, ?_⟩
  · rw [toImag_apply, h33]
    simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    push_cast
    linear_combination (1 - (α : ℂ) / (rr x : ℂ)) * Complex.I_mul_I
  · rw [toImag_apply]
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [det_toImag, hdet]
    push_cast
    ring

/-- (11a) in real time does not satisfy √−g = 1 in first order: |gDS q| = −(1 + q/r)³(1 − q/r) has the derivative
−2/r ≠ 0 at q = 0, where `g4b`'s has 0 (`Eq159` (iii)). The formula of p. 159 is evaluated in `Eq159` (iv) outside
the coordinate condition under which (50) of 1916 was derived. -/
theorem gDS_det {x : Pt} (hx : rr x ≠ 0) :
    HasDerivAt (fun q => (gDS q x).det) (-2 / rr x) 0 ∧ -2 / rr x ≠ 0 := by
  have e : (fun q => (gDS q x).det) = fun q => (-1 - q / rr x) ^ 3 * (1 - q / rr x) := by
    funext q
    simp only [gDS, Matrix.det_diagonal, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨?_, div_ne_zero (by norm_num) hx⟩
  rw [e]
  have h1 : HasDerivAt (fun q : ℝ => -1 - q / rr x) (-(1 / rr x)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const (rr x)).const_sub (-1)
  have h2 : HasDerivAt (fun q : ℝ => 1 - q / rr x) (-(1 / rr x)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const (rr x)).const_sub 1
  have h3 := (h1.fun_pow 3).mul h2
  simp only [zero_div, sub_zero] at h3
  convert h3 using 1
  field_simp
  norm_num

/-- ξ = (x₁, x₂, x₃, 0)/2r: x = x′ + q ξ(x′) is x = x′(1 + q/2r′), so r = r′ + q/2. -/
noncomputable def xiDS : Pt → Pt := fun z i => xs z i / (2 * rr z)

theorem hxiDS {y : Pt} (hy : rr y ≠ 0) (a : Fin 4) : DifferentiableAt ℝ (fun z => xiDS z a) y :=
  differentiableAt_div_fun (differentiableAt_xs y a)
    (((contDiffAt_rr hy).differentiableAt (by norm_num)).const_mul 2) (mul_ne_zero two_ne_zero hy)

theorem pd_xiDS {y : Pt} (hy : rr y ≠ 0) (i c : Fin 4) :
    pd (fun z => xiDS z i) c y = (ee i c * (2 * rr y) - xs y i * (2 * (xs y c / rr y))) / (2 * rr y) ^ 2 := by
  have hr : DifferentiableAt ℝ rr y := (contDiffAt_rr hy).differentiableAt (by norm_num)
  show pd (fun z => xs z i / (2 * rr z)) c y = _
  rw [pd_div_fun (differentiableAt_xs y i) (hr.const_mul 2) (mul_ne_zero two_ne_zero hy) c, pd_xs,
    pd_const_mul hr, pd_rr hy]

theorem gpull_g4b_eq {y : Pt} (hy : rr y ≠ 0) (a b : Fin 4) :
    (fun q => Einstein1915.Nov11.gpull (g4b q) (shiftMap xiDS q) y a b) = fun q =>
      ∑ ν, (∑ μ, ((if μ = a then 1 else 0) + q * pd (fun z => xiDS z μ) a y)
          * (eta4 μ ν + q * h4 (y + q • xiDS y) μ ν))
        * ((if ν = b then 1 else 0) + q * pd (fun z => xiDS z ν) b y) := by
  funext q
  simp only [Einstein1915.Nov11.gpull, Matrix.mul_apply, transpose_apply, jac_shift (hxiDS hy), g4b_apply]
  rfl

/-- p. 159, "Die Werte für die t_μσ hängen durchaus von der Koordinatenwahl ab", for `Eq159` (iv): under
x = x′ + q ξ(x′) with ξ = `xiDS` (x = x′(1 + q/2r′)), the field `g4b q` of |g| = 1 pulled back (leg 6's `gpull`)
has at every point off the axis the value of `gDS q` at q = 0 and the same first-order part −δ_ab/r. So (11a) in
real time is the field quoted on p. 159 in other coordinates, to first order in q. -/
theorem gDS_pull_g4b {y : Pt} (hy : rr y ≠ 0) (a b : Fin 4) :
    Einstein1915.Nov11.gpull (g4b 0) (shiftMap xiDS 0) y a b = gDS 0 y a b
    ∧ HasDerivAt (fun q => Einstein1915.Nov11.gpull (g4b q) (shiftMap xiDS q) y a b) (hDS y a b) 0
    ∧ HasDerivAt (fun q => gDS q y a b) (hDS y a b) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrFun (gpull_g4b_eq hy a b) 0
    simp only [zero_mul, add_zero] at h
    rw [h]
    simp only [Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> simp [eta4, gDS]
  · rw [gpull_g4b_eq hy]
    have hJ : ∀ μ c : Fin 4, HasDerivAt (fun q : ℝ => (if μ = c then 1 else 0) + q * pd (fun z => xiDS z μ) c y)
        (pd (fun z => xiDS z μ) c y) 0 := fun μ c => (hasDerivAt_mul_const _).const_add _
    have hM : ∀ μ ν : Fin 4, HasDerivAt (fun q : ℝ => eta4 μ ν + q * h4 (y + q • xiDS y) μ ν) (h4 y μ ν) 0 := by
      intro μ ν
      have hc : ContinuousAt (fun q : ℝ => h4 (y + q • xiDS y) μ ν) 0 := by
        have hl : ContinuousAt (fun q : ℝ => y + q • xiDS y) 0 := by fun_prop
        have hh : ContinuousAt (fun z => h4 z μ ν) y := (contDiffAt_h4 hy μ ν).continuousAt
        exact ContinuousAt.comp_of_eq (g := fun z => h4 z μ ν) (f := fun q : ℝ => y + q • xiDS y) hh hl
          (by rw [zero_smul, add_zero])
      simpa using (hasDerivAt_mul_self hc).const_add (eta4 μ ν)
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun ν _ =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (hJ μ a).mul (hM μ ν)).mul (hJ ν b)
    convert h using 1
    simp only [zero_mul, add_zero, zero_smul, Fin.sum_univ_four, pd_xiDS hy]
    fin_cases a <;> fin_cases b <;> simp [hDS, h4, eta4, xs, ee, tt] <;> field_simp <;> ring
  · have e : (fun q => gDS q y a b) = fun q => eta4 a b + q * hDS y a b := by
      funext q; rw [gDS_eq]; simp [Matrix.add_apply, Matrix.smul_apply]
    rw [e]
    simpa using (hasDerivAt_mul_const (hDS y a b)).const_add (eta4 a b)

/-- γ′_44 = x₁² + x₂², all other components 0: `hW157` moved to the 44 place, where it satisfies (5). -/
noncomputable def hW44 : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if a = 3 ∧ b = 3 then z 0 ^ 2 + z 1 ^ 2 else 0

/-- T_44 = 2/κ, all other components 0 (T of (6) for `hW44`). -/
noncomputable def TW44 (κ : ℝ) : Fin 4 → Fin 4 → Pt → ℝ := fun a b _ => if a = 3 ∧ b = 3 then 2 / κ else 0

theorem hW44_apply (z : Pt) (a b : Fin 4) :
    hW44 z a b = if a = 3 ∧ b = 3 then z 0 ^ 2 + z 1 ^ 2 else 0 := rfl

theorem cd2_hW44 (y : Pt) (a b : Fin 4) : ContDiffAt ℝ 2 (fun z => hW44 z a b) y := by
  by_cases h : a = 3 ∧ b = 3
  · obtain ⟨rfl, rfl⟩ := h
    have e : (fun z => hW44 z 3 3) = fun z : Pt => z 0 ^ 2 + z 1 ^ 2 := funext fun z => by simp [hW44_apply]
    rw [e]; fun_prop
  · have e : (fun z => hW44 z a b) = fun _ => (0 : ℝ) := funext fun z => by simp only [hW44_apply, h, ↓reduceIte]
    rw [e]; exact contDiffAt_const

theorem div5_hW44 (μ : Fin 4) (y : Pt) : div5 hW44 μ y = 0 := by
  have h : ∀ α : Fin 4, pd (fun z => hW44 z μ α) α y = 0 := by
    intro α
    by_cases h : μ = 3 ∧ α = 3
    · obtain ⟨rfl, rfl⟩ := h
      have e : (fun z => hW44 z 3 3) = fun z : Pt => z 0 ^ 2 + z 1 ^ 2 := funext fun z => by simp [hW44_apply]
      rw [e, pd_q]; simp
    · have e : (fun z => hW44 z μ α) = fun _ => (0 : ℝ) := funext fun z => by simp only [hW44_apply, h, ↓reduceIte]
      rw [e, pd_const]
  simp only [div5, h, Finset.sum_const_zero]

theorem box6_hW44 (κ : ℝ) (hκ : κ ≠ 0) (ϱ σ : Fin 4) (y : Pt) : box6 hW44 ϱ σ y = 2 * κ * TW44 κ ϱ σ y := by
  by_cases h : ϱ = 3 ∧ σ = 3
  · obtain ⟨rfl, rfl⟩ := h
    have e : (fun z => hW44 z 3 3) = fun z : Pt => z 0 ^ 2 + z 1 ^ 2 := funext fun z => by simp [hW44_apply]
    simp only [box6, e, pd2_q, Fin.sum_univ_four, TW44]
    simp
    field_simp
    norm_num
  · have e : (fun z => hW44 z ϱ σ) = fun _ => (0 : ℝ) := funext fun z => by simp only [hW44_apply, h, ↓reduceIte]
    simp only [box6, e, pd2_zero, Finset.sum_const_zero, TW44, h, ↓reduceIte, mul_zero]

theorem trp_hW44 : trp hW44 = fun z : Pt => z 0 ^ 2 + z 1 ^ 2 := by
  funext z; simp [trp, hW44_apply]

/-- `Eq8` (iii) for a field that satisfies (5) as well as (6): for γ′_44 = x₁² + x₂² (T_44 = 2/κ) the printed row of
p. 157, its last term at a single λ, fails at (1, 1, 0, 0) for every λ, as for `hW157`. -/
theorem eq8_iii_gauge (κ : ℝ) (hκ : κ ≠ 0) :
    (∀ (μ : Fin 4) (y : Pt), div5 hW44 μ y = 0)
    ∧ (∀ (ϱ σ : Fin 4) (y : Pt), box6 hW44 ϱ σ y = 2 * κ * TW44 κ ϱ σ y)
    ∧ ∀ l : Fin 4, ∃ μ : Fin 4,
        rhs8 (prime3 hW44) (TW44 κ) μ ![1, 1, 0, 0] ≠ ∑ σ, pd (brk157lit hW44 κ l μ σ) σ ![1, 1, 0, 0] := by
  refine ⟨div5_hW44, fun ϱ σ y => box6_hW44 κ hκ ϱ σ y, fun l => ?_⟩
  have hC := cd2_hW44 ![1, 1, 0, 0]
  have hT : ∀ ϱ σ, box6 hW44 ϱ σ ![1, 1, 0, 0] = 2 * κ * TW44 κ ϱ σ ![1, 1, 0, 0] := fun ϱ σ =>
    box6_hW44 κ hκ ϱ σ _
  have key : ∀ μ, rhs8 (prime3 hW44) (TW44 κ) μ ![1, 1, 0, 0]
      - ∑ σ, pd (brk157lit hW44 κ l μ σ) σ ![1, 1, 0, 0]
      = 1 / (16 * κ) * (∑ k, 2 * pd (trp hW44) k ![1, 1, 0, 0] * pd2 (trp hW44) k μ ![1, 1, 0, 0]
        - 2 * pd (trp hW44) l ![1, 1, 0, 0] * pd2 (trp hW44) l μ ![1, 1, 0, 0]) := fun μ => by
    rw [lit_sub hC, eq8_i hC κ hκ (TW44 κ) hT μ]; ring
  rcases fin4_cases l with rfl | rfl | rfl | rfl
  · refine ⟨1, fun h => ?_⟩
    have := key 1
    rw [h, sub_self, trp_hW44] at this
    simp only [pd_q, pd2_q, Fin.sum_univ_four] at this
    norm_num at this
    exact hκ this
  all_goals
    refine ⟨0, fun h => ?_⟩
    have := key 0
    rw [h, sub_self, trp_hW44] at this
    simp only [pd_q, pd2_q, Fin.sum_univ_four] at this
    norm_num at this
    exact hκ this

end Einstein1918.Gravitationswellen
