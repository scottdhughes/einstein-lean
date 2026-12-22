import EinsteinFormal.Grundlage1916.Proofs38
import EinsteinFormal.Gravitationswellen1918.Statements39

/-!
# Proofs for *Über Gravitationswellen* (1918), introduction and § 1, leg 39

The nine Props of `Statements39.lean`.

* (1): ∂(Λx)_μ/∂x_a = Λ_μa (`pd_mulVec`), so the matrix of x = Λx′ is Λ (`jac_linMap`) and the transformation law
  gives Λᵀ g(Λx′) Λ; Λᵀ(−1)Λ = −1 exactly when ΛᵀΛ = 1; `eq1`.
* (2): g symmetric near the point makes [μν, α] and {μν, α} symmetric in μ, ν there (`br_symm_of_ev`,
  `chr_symm_of_ev`); the printed left side is then R_μν + S_μν of 4 November after renaming the summation indices
  (`lhs2_eq_RS`), and G_μν by leg 2's `eq12_13`; `eq2`.
* The scalar row and (3): sums over Fin 4 (`eqScalar155`, `eq3`; (3) is its own inverse because ½ · 4 = 2).
* (7), static: a field invariant under the shifts x ↦ x + t e₄ has ∂/∂x₄ = 0 (`pd3_eq_zero_of_inv`), r and leg 37's
  `ballPot` are (`rr_shift4`, `ballPot_shift4`), and (6)'s left side is then Δ (`box6_static`); inside the sphere Δ
  `ballPot` is 4πCρ₀ by leg 37's `lap3_inside`, so (6) with T_μν = ρ₀ holds exactly when C = ϰ/2π, and outside it is 0
  (leg 37's `eq68a`); `eq7`.
* Second derivatives at a point: linearity of ∂² under C² at the point, through the neighbourhood where C² holds
  (`ev_cd2`, `pd2_sub_cmul_sum`), and ∂²γ′ of (3) (`pd2_prime3`).
* (4): (2a) + δ_μν × the scalar row is (4) for γ′, with ∂²/∂x_μ∂x_ν of Σ_α γ_αα exchanged by Schwarz (`eq4_lhs`); the
  converse through the scalar row recovered from (4) by contraction; `eq4`.
* (6): with (5) near the point, Σ_α ∂²γ′_mα/∂x_n∂x_α = ∂/∂x_n (Σ_α ∂γ′_mα/∂x_α) = 0 after Schwarz, which removes the
  three other terms of (4) (`eq6_lhs`); no symmetry of γ′ is used; the control x₁² (`pd2_sq0`, `pd2_hSq`); `eq6`.
* (5): the matrix of x = x′ + ε ξ(x′) is 1 + ε ∂ξ (`jac_shift`), so the pulled-back field is an explicit polynomial in
  ε with γ evaluated at y + ε ξ(y) (`gpull_shift_eq`); its value −1 at ε = 0 (`eq5_zero`) and its derivative γ_ab −
  ∂ξ_a/∂x_b − ∂ξ_b/∂x_a at 0 (`eq5_i`, through leg 37's `hasDerivAt_mul_self` with γ continuous at y); the third
  derivatives of ξ exchanged in their last two places by Schwarz for ∂ξ (`pd3_s23`) and in their first two by Schwarz
  for ξ near the point carried through one more derivative (`pd3_s12`), so (2a)'s left side does not change
  (`pd2_gshift`, `eq5_ii`); (5)'s left side for γ′ shifts by −Σ_α ∂²ξ_μ/∂x_α² (`eq5_iii`); the control: `gshift hCtl
  xiX` is the field `hQ` with γ_23 = γ_32 = x₁² (`pd_xiX`, `gshift_hCtl`), which is its own γ′ (`prime3_hQ`) and has
  the divergence 0 (`pd_hQ`) and (2a)'s left side 2 at μ = 2, ν = 3 (`pd2_hQ`); `div5_prime3_hCtl`; `eq5`.
* (2a): along `gamFam γ`, ∂g_ab/∂x_c = ε ∂γ_ab/∂x_c (`pd_gamFam`), so [μν, α] = ε [μν, α]_γ (`br_gamFam`) and {μν, σ}
  = ε CF(ε), CF = Σ_α (g_ε)^{σα} [μν, α]_γ (`CF`, `chr_gamFam`); (g_0)⁻¹ = −1 (`inv_gamFam0`, `det_gamFam0`), so CF(0)
  = −[μν, σ]_γ (`CF_zero`); (2)'s left side is ε times a function continuous at 0 (`lhs2_gamFam`), the continuity of
  ∂CF/∂x in ε through the joint C¹ of (ε, x) ↦ CF (`contAt_inv_gamFam`, `contAt_CF`, `contAt_pdCF`, as leg 37's
  `contAt_pdGF`), so the first-order part is Σ_α ∂[μν, α]/∂x_α − Σ_α ∂[μα, α]/∂x_ν (`hasDerivAt_lhs2`, `pd_CF0`),
  which is −½ (2a)'s left side (`pd_br`; no Schwarz); the right side likewise (`hasDerivAt_rhs2`); the iff by the
  uniqueness of the derivative; `eq2a`.
* Further lemmas: the real-time (2a) and (1), `boostR_keeps`, `boostC_eq_orth`, `div5_hSq`, `hSq_not5`, `src_shift`,
  `eq2a_gauge`; the rest after reading it): (2a) along leg 37's `gfam` = (4) + ε γ of 1916, x₄ the real time, whose
  first term is the wave operator ∂₁² + ∂₂² + ∂₃² − ∂₄² (`sgn4`, `lhs2aR`, `rhs2aR`, `CFR`, `chr_gfam`, `chr_gfam0`,
  `CFR_zero`, `contAt_inv_gfam`, `contAt_CFR`, `contAt_pdCFR`, `lhs2_gfam`, `hasDerivAt_lhs2R`, `pd_CFR0`,
  `hasDerivAt_rhs2R`, `eq2a_real`); (1) in real time, Λᵀ η Λ = η (`eq1_real_ii`, `eq1_real_iii`); the boost with v = 3/5
  keeps η and is not one of `Eq1`'s Λ (`boostR_keeps`); `hSq` violates (5) near every point (`div5_hSq`, `hSq_not5`);
  the source's first-order part is unchanged by x = x′ + ε ξ(x′) (`src_shift`), so (2a) is the same equation before and
  after (`eq2a_gauge`); carried to x₄ = it the boost is complex orthogonal (`boostC_eq_orth`; the algebra of `Eq1` over
  ℂ, `eq1_complex`); (2) as an exact equation is (2a) of 25 November (`eq2_exact`); `Eq2` (i) fails for a field
  symmetric where x₁ = 0 only (`gNS`, `pd_gNS`, `chr_gNS0`, `eq2_needs_symm_near`); (5) at the point alone does not give
  (6) (`eq6_needs_near`); ∂/∂x₄ = 0 everywhere is weaker than independence of x₄ (`fJump`, `fJump_not_cont`,
  `fJump_pd3`); the left side of (4) is divergence-free for C³ γ′ (`div_lhs4`, through `pd3_s12`, `pd3_s23`), so (4)
  near the point forces Σ_ν ∂T_μν/∂x_ν = 0 for κ ≠ 0 (`eq4_conserves`); the four relations g′_1a = 0 cannot be
  prescribed by an invertible substitution (`four_relations_not_free`).
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt pd pd2 br chr R13a S13b ricci pd_eq_of_eventuallyEq pd_add pd_sub pd_neg pd_sum pd_const
  pd_const_mul pd2_comm differentiableAt_pd eq12_13 contDiffAt_pd)
open Einstein1915.Nov18 (rr)
open Einstein1916.Grundlage (delta lap3 ballPot pd_coord' pd_cmul pd_cmul_fun pd2_cmul pd_neg_fun pd2_neg pd2_zero
  lap3_inside eq68a hasDerivAt_mul_self hasDerivAt_of_eq_mul contAt_sum pd_sq_coord contDiffAt_pd2' contDiffAt_inv4
  contDiffAt_br1 gfam gfam_apply gfam_zero flatMetric flat_apply flat_inv det_flat br_gfam)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1918.Gravitationswellen

/-! ## (1) -/

theorem pd_mulVec (Λ : Matrix (Fin 4) (Fin 4) ℝ) (μ a : Fin 4) (y : Pt) :
    pd (fun z => (Λ *ᵥ z) μ) a y = Λ μ a := by
  have e : (fun z : Pt => (Λ *ᵥ z) μ) = fun z => ∑ k, Λ μ k * z k := by
    funext z; simp [Matrix.mulVec, dotProduct]
  rw [e, pd_sum (fun k => (differentiableAt_apply k y).const_mul _)]
  simp only [pd_cmul, pd_coord']
  simp [Finset.sum_ite_eq']

theorem jac_linMap (Λ : Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Einstein1915.Nov11.jac (linMap Λ) y = Λ := by
  ext μ a; simp [Einstein1915.Nov11.jac, linMap, pd_mulVec]

theorem eq1 : Eq1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ ε z μ ν
    simp [gamFam, delta, Matrix.one_apply]
  · intro Λ y
    simp only [Einstein1915.Nov11.gpull, jac_linMap]
    constructor
    · intro h
      have := congrArg Neg.neg h
      simpa [Matrix.mul_neg] using this
    · intro h; simp [h]
  · intro Λ hΛ γ ε y
    simp only [Einstein1915.Nov11.gpull, jac_linMap, gamFam, linMap]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, hΛ, Matrix.mul_smul,
      Matrix.smul_mul]

/-! ## (2) -/

theorem br_symm_of_ev {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hs : ∀ᶠ z in 𝓝 x, ∀ a b, g z a b = g z b a)
    (μ ν α : Fin 4) : br g μ ν α x = br g ν μ α x := by
  have e : pd (fun y => g y μ ν) α x = pd (fun y => g y ν μ) α x :=
    pd_eq_of_eventuallyEq (hs.mono fun z hz => hz μ ν) α
  simp only [br, e]; ring

theorem chr_symm_of_ev {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hs : ∀ᶠ z in 𝓝 x, ∀ a b, g z a b = g z b a)
    (μ ν σ : Fin 4) : chr g μ ν σ x = chr g ν μ σ x := by
  simp only [chr, br_symm_of_ev hs]

theorem lhs2_eq_RS {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hs : ∀ᶠ z in 𝓝 x, ∀ a b, g z a b = g z b a)
    (μ ν : Fin 4) : lhs2 g μ ν x = R13a g μ ν x + S13b g μ ν x := by
  simp only [lhs2, R13a, S13b]
  have h1 : ∑ α, ∑ β, chr g μ α β x * chr g ν β α x = ∑ α, ∑ β, chr g μ α β x * chr g β ν α x :=
    sum_congr rfl fun α _ => sum_congr rfl fun β _ => by rw [chr_symm_of_ev hs ν β α]
  have h2 : ∑ α, ∑ β, chr g μ ν α x * chr g α β β x = ∑ β, ∑ α, chr g μ ν α x * chr g α β β x :=
    Finset.sum_comm
  rw [h1, h2]; ring

theorem eq2 : Eq2 := by
  refine ⟨fun g x hs μ ν => lhs2_eq_RS hs μ ν, ?_⟩
  intro U g hU hC2 hs hdet x hx μ ν
  have hev : ∀ᶠ z in 𝓝 x, ∀ a b, g z a b = g z b a :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => hs z hz
  obtain ⟨h1, h2⟩ := eq12_13 U g hU hC2 hs hdet x hx μ ν
  rw [lhs2_eq_RS hev, h1, h2]

/-! ## The scalar row and (3) -/

theorem eqScalar155 : EqScalar155 := by
  have hL : ∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
      ∑ μ, ∑ ν, -(1 / 2) * delta μ ν * lhs2a γ μ ν y = scalL γ y := by
    intro γ y
    simp only [lhs2a, scalL, delta, Fin.sum_univ_four, of_apply]
    norm_num; ring
  have hR : ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt),
      ∑ μ, ∑ ν, -(1 / 2) * delta μ ν * rhs2a κ T μ ν y = scalR κ T y := by
    intro κ T y
    simp only [rhs2a, scalR, delta, Fin.sum_univ_four, of_apply]
    norm_num; ring
  refine ⟨hL, hR, fun γ κ T y h => ?_⟩
  rw [← hL, ← hR]
  exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by rw [h μ ν]

theorem eq3 : Eq3 := by
  intro γ z
  refine ⟨?_, ?_⟩
  · simp only [prime3, delta, Fin.sum_univ_four, of_apply]; norm_num; ring
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [prime3, delta, Fin.sum_univ_four] <;> ring

/-! ## (7), the static case -/

theorem pd3_eq_zero_of_inv {f : Pt → ℝ} (hf : ∀ (z : Pt) (t : ℝ), f (z + t • Pi.single 3 1) = f z) (z : Pt) :
    pd f 3 z = 0 := by
  by_cases hd : DifferentiableAt ℝ f z
  · have hl : HasDerivAt (fun t : ℝ => z + t • (Pi.single 3 1 : Pt)) (Pi.single 3 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 3 1 : Pt)).const_add z
    have hc : HasDerivAt (fun t : ℝ => f (z + t • (Pi.single 3 1 : Pt))) (fderiv ℝ f z (Pi.single 3 1)) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hconst : (fun t : ℝ => f (z + t • (Pi.single 3 1 : Pt))) = fun _ => f z := funext fun t => hf z t
    rw [hconst] at hc
    exact (hc.unique (hasDerivAt_const (0 : ℝ) (f z))).symm ▸ rfl
  · simp [pd, fderiv_zero_of_not_differentiableAt hd]

theorem rr_shift4 (z : Pt) (t : ℝ) : rr (z + t • Pi.single 3 1) = rr z := by
  simp [rr]

theorem ballPot_shift4 (C ρ₀ R : ℝ) (z : Pt) (t : ℝ) : ballPot C ρ₀ R (z + t • Pi.single 3 1) = ballPot C ρ₀ R z := by
  simp only [ballPot, rr_shift4]

theorem box6_static {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {μ ν : Fin 4} (h : ∀ z, pd (fun w => γ' w μ ν) 3 z = 0)
    (y : Pt) : box6 γ' μ ν y = lap3 (fun z => γ' z μ ν) y := by
  have h3 : pd2 (fun z => γ' z μ ν) 3 3 y = 0 := by
    show pd (pd (fun z => γ' z μ ν) 3) 3 y = 0
    have e : pd (fun z => γ' z μ ν) 3 = fun _ => 0 := funext h
    rw [e, pd_const]
  simp only [box6, lap3, Fin.sum_univ_four, h3]; ring

theorem eq7 : Eq7 := by
  refine ⟨fun γ' μ ν y h => box6_static h y, ?_, ?_⟩
  · intro γ' μ ν C ρ₀ R κ x hγ hρ hx
    have e : (fun z => γ' z μ ν) = ballPot C ρ₀ R := funext hγ
    have h4 : ∀ z, pd (fun w => γ' w μ ν) 3 z = 0 := fun z => by
      rw [e]; exact pd3_eq_zero_of_inv (ballPot_shift4 C ρ₀ R) z
    rw [box6_static h4, e, lap3_inside C ρ₀ R x hx]
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    constructor
    · intro h; field_simp; nlinarith [mul_left_cancel₀ hρ (show ρ₀ * (2 * Real.pi * C) = ρ₀ * κ by linarith)]
    · intro h; rw [h]; field_simp; ring
  · intro γ' μ ν C ρ₀ R x hγ h0 hR
    have e : (fun z => γ' z μ ν) = ballPot C ρ₀ R := funext hγ
    have h4 : ∀ z, pd (fun w => γ' w μ ν) 3 z = 0 := fun z => by
      rw [e]; exact pd3_eq_zero_of_inv (ballPot_shift4 C ρ₀ R) z
    rw [box6_static h4, e]
    exact eq68a.2.2.1 C ρ₀ R x h0 hR

/-! ## Second derivatives at a point: linearity under C² at the point -/

theorem ev_cd2 {f : Pt → ℝ} {y : Pt} (h : ContDiffAt ℝ 2 f y) : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 f z :=
  h.eventually (by simp)

theorem pd2_sub_cmul_sum {f : Pt → ℝ} {F : Fin 4 → Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 2 f y)
    (hF : ∀ i, ContDiffAt ℝ 2 (F i) y) (k : ℝ) (c d : Fin 4) :
    pd2 (fun z => f z - k * ∑ i, F i z) c d y = pd2 f c d y - k * ∑ i, pd2 (F i) c d y := by
  have hev : pd (fun z => f z - k * ∑ i, F i z) c =ᶠ[𝓝 y] fun z => pd f c z - k * ∑ i, pd (F i) c z := by
    have hF' : ∀ᶠ z in 𝓝 y, ∀ i, ContDiffAt ℝ 2 (F i) z := Filter.eventually_all.2 fun i => ev_cd2 (hF i)
    filter_upwards [ev_cd2 hf, hF'] with z hfz hFz
    have hd : ∀ i, DifferentiableAt ℝ (F i) z := fun i => (hFz i).differentiableAt (by simp)
    rw [pd_sub (hfz.differentiableAt (by simp)) ((DifferentiableAt.fun_sum fun i _ => hd i).const_mul k),
      pd_const_mul (DifferentiableAt.fun_sum fun i _ => hd i), pd_sum hd]
  show pd (pd (fun z => f z - k * ∑ i, F i z) c) d y = pd (pd f c) d y - k * ∑ i, pd (pd (F i) c) d y
  rw [pd_eq_of_eventuallyEq hev d]
  have hd : ∀ i, DifferentiableAt ℝ (pd (F i) c) y := fun i => differentiableAt_pd (hF i) c
  rw [pd_sub (differentiableAt_pd hf c) ((DifferentiableAt.fun_sum fun i _ => hd i).const_mul k),
    pd_const_mul (DifferentiableAt.fun_sum fun i _ => hd i), pd_sum hd]

/-- ∂²γ′_ab/∂x_c∂x_d of (3) at y, for γ C² at y. -/
theorem pd2_prime3 {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (a b c d : Fin 4) : pd2 (fun z => prime3 γ z a b) c d y
      = pd2 (fun z => γ z a b) c d y - 1 / 2 * delta a b * ∑ α, pd2 (fun z => γ z α α) c d y := by
  have e : (fun z => prime3 γ z a b) = fun z => γ z a b - (1 / 2 * delta a b) * ∑ α, γ z α α := by
    funext z; simp [prime3]
  rw [e, pd2_sub_cmul_sum (hC a b) (fun α => hC α α)]

/-! ## (4) -/

theorem eq4_lhs {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (μ ν : Fin 4) : lhs2a γ μ ν y + delta μ ν * scalL γ y = lhs4 (prime3 γ) μ ν y := by
  have hsum : ∑ α, pd2 (fun z => γ z α α) μ ν y = ∑ α, pd2 (fun z => γ z α α) ν μ y :=
    sum_congr rfl fun α _ => pd2_comm (hC α α) μ ν
  simp only [lhs4, pd2_prime3 hC]
  simp only [Fin.sum_univ_four] at hsum
  fin_cases μ <;> fin_cases ν <;> simp [lhs2a, scalL, delta, Fin.sum_univ_four] at hsum ⊢ <;>
    linear_combination (1 / 2 : ℝ) * hsum

theorem eq4 : Eq4 := by
  intro γ y hC
  have hR : ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4),
      rhs2a κ T μ ν y + delta μ ν * scalR κ T y = 2 * κ * T μ ν y := by
    intro κ T μ ν; simp only [rhs2a, scalR, delta, of_apply]; split_ifs <;> ring
  refine ⟨eq4_lhs hC, hR, fun κ T => ⟨fun h μ ν => ?_, fun h μ ν => ?_⟩⟩
  · rw [← eq4_lhs hC, h μ ν, eqScalar155.2.2 γ κ T y h, hR]
  · have hL := eqScalar155.1 γ y
    have htr : ∑ μ, lhs4 (prime3 γ) μ μ y = 2 * scalL γ y := by
      simp only [← eq4_lhs hC]
      simp only [delta, Fin.sum_univ_four, of_apply] at hL ⊢; norm_num at hL ⊢; linarith
    have htrT : ∑ μ, lhs4 (prime3 γ) μ μ y = 2 * scalR κ T y := by
      simp only [h, scalR, Fin.sum_univ_four]; ring
    have hs : scalL γ y = scalR κ T y := by linarith
    have := eq4_lhs hC μ ν
    rw [h μ ν, hs] at this
    have h2 := hR κ T μ ν
    linarith

/-! ## (6) -/

theorem eq6_lhs {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y)
    (h5 : ∀ᶠ z in 𝓝 y, ∀ μ, div5 γ' μ z = 0) (μ ν : Fin 4) :
    lhs4 γ' μ ν y = box6 γ' μ ν y := by
  have hA : ∀ m n : Fin 4, ∑ α, pd2 (fun z => γ' z m α) n α y = 0 := by
    intro m n
    have e1 : ∑ α, pd2 (fun z => γ' z m α) n α y = pd (fun z => ∑ α, pd (fun w => γ' w m α) α z) n y := by
      rw [pd_sum fun α => differentiableAt_pd (hC m α) α]
      exact sum_congr rfl fun α _ => pd2_comm (hC m α) n α
    have e2 : (fun z => ∑ α, pd (fun w => γ' w m α) α z) =ᶠ[𝓝 y] fun _ => 0 :=
      h5.mono fun z hz => hz m
    rw [e1, pd_eq_of_eventuallyEq e2, pd_const]
  simp only [lhs4, box6, hA]; ring

theorem pd2_sq0 (c d : Fin 4) (y : Pt) : pd2 (fun z : Pt => z 0 ^ 2) c d y = if c = 0 ∧ d = 0 then 2 else 0 := by
  show pd (pd (fun z : Pt => z 0 ^ 2) c) d y = _
  have e : pd (fun z : Pt => z 0 ^ 2) c = fun z => (if (0 : Fin 4) = c then 2 else 0) * z 0 := by
    funext z; rw [Einstein1916.Grundlage.pd_sq_coord]; split_ifs <;> ring
  rw [e, pd_cmul, pd_coord']
  by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> simp [hc, hd, eq_comm]

theorem pd2_hSq (a b c d : Fin 4) (y : Pt) :
    pd2 (fun z => hSq z a b) c d y = if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 2 else 0 := by
  by_cases hab : a = 0 ∧ b = 0
  · have e : (fun z => hSq z a b) = fun z : Pt => z 0 ^ 2 := by funext z; simp [hSq, hab]
    rw [e, pd2_sq0]; simp [hab]
  · have e : (fun z => hSq z a b) = fun _ : Pt => (0 : ℝ) := by funext z; simp [hSq, hab]
    rw [e, pd2_zero]
    by_cases ha : a = 0 <;> simp_all

theorem eq6 : Eq6 := by
  refine ⟨fun γ' y hC h5 => ⟨eq6_lhs hC h5, fun κ T => ?_⟩, fun y => ?_⟩
  · simp only [eq6_lhs hC h5]
  · simp [lhs4, box6, pd2_hSq, Fin.sum_univ_four, delta]

/-! ## (5): the substitution x = x′ + ε ξ(x′) -/

theorem jac_shift {ξ : Pt → Pt} {y : Pt} (hξ : ∀ a, DifferentiableAt ℝ (fun z => ξ z a) y) (ε : ℝ) (μ a : Fin 4) :
    Einstein1915.Nov11.jac (shiftMap ξ ε) y μ a = (if μ = a then 1 else 0) + ε * pd (fun z => ξ z μ) a y := by
  have e : (fun z => shiftMap ξ ε z μ) = fun z => z μ + ε * ξ z μ := by funext z; simp [shiftMap]
  simp only [Einstein1915.Nov11.jac, of_apply, e]
  rw [pd_add (differentiableAt_apply μ y) ((hξ μ).const_mul ε), pd_coord', pd_cmul]

theorem gamFam_apply (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (z : Pt) (μ ν : Fin 4) :
    gamFam γ ε z μ ν = -(if μ = ν then 1 else 0) + ε * γ z μ ν := by
  simp [gamFam, Matrix.one_apply]

theorem gpull_shift_eq {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {ξ : Pt → Pt} {y : Pt}
    (hξ : ∀ a, DifferentiableAt ℝ (fun z => ξ z a) y) (a b : Fin 4) :
    (fun ε => Einstein1915.Nov11.gpull (gamFam γ ε) (shiftMap ξ ε) y a b) = fun ε =>
      ∑ ν, (∑ μ, ((if μ = a then 1 else 0) + ε * pd (fun z => ξ z μ) a y)
          * (-(if μ = ν then 1 else 0) + ε * γ (y + ε • ξ y) μ ν))
        * ((if ν = b then 1 else 0) + ε * pd (fun z => ξ z ν) b y) := by
  funext ε
  simp only [Einstein1915.Nov11.gpull, Matrix.mul_apply, transpose_apply, jac_shift hξ, gamFam_apply]
  rfl

theorem eq5_i {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {ξ : Pt → Pt} {y : Pt}
    (hγ : ∀ a b, ContinuousAt (fun z => γ z a b) y) (hξ : ∀ a, DifferentiableAt ℝ (fun z => ξ z a) y) (a b : Fin 4) :
    HasDerivAt (fun ε => Einstein1915.Nov11.gpull (gamFam γ ε) (shiftMap ξ ε) y a b) (gshift γ ξ y a b) 0 := by
  rw [gpull_shift_eq hξ]
  have hJ : ∀ μ c : Fin 4, HasDerivAt (fun ε : ℝ => (if μ = c then 1 else 0) + ε * pd (fun z => ξ z μ) c y)
      (pd (fun z => ξ z μ) c y) 0 := fun μ c => by
    exact (hasDerivAt_mul_const (pd (fun z => ξ z μ) c y)).const_add _
  have hM : ∀ μ ν : Fin 4, HasDerivAt (fun ε : ℝ => -(if μ = ν then 1 else 0) + ε * γ (y + ε • ξ y) μ ν)
      (γ y μ ν) 0 := fun μ ν => by
    have hc : ContinuousAt (fun ε : ℝ => γ (y + ε • ξ y) μ ν) 0 := by
      have hl : ContinuousAt (fun ε : ℝ => y + ε • ξ y) 0 := by fun_prop
      exact ContinuousAt.comp_of_eq (hγ μ ν) hl (by simp)
    simpa using (hasDerivAt_mul_self hc).const_add (-(if μ = ν then (1 : ℝ) else 0))
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun ν _ =>
    (HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (hJ μ a).mul (hM μ ν)).mul (hJ ν b)
  convert h using 1
  simp only [gshift, of_apply, zero_mul, add_zero, zero_smul]
  simp [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem eq5_zero (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ξ : Pt → Pt) (y : Pt)
    (hξ : ∀ a, DifferentiableAt ℝ (fun z => ξ z a) y) :
    Einstein1915.Nov11.gpull (gamFam γ 0) (shiftMap ξ 0) y = -1 := by
  ext a b
  have h := congrFun (gpull_shift_eq (γ := γ) hξ a b) 0
  simp only [zero_mul, add_zero] at h
  rw [h]
  simp [Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> simp

/-- Third derivatives of a C³ function: T(b, c, d) = ∂_d ∂_c ∂_b f at y. -/
theorem pd3_s12 {f : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 3 f y) (b c d : Fin 4) :
    pd2 (pd f b) c d y = pd2 (pd f c) b d y := by
  show pd (pd (pd f b) c) d y = pd (pd (pd f c) b) d y
  have hev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 f z := (hf.eventually (by simp)).mono fun z hz => hz.of_le (by norm_num)
  exact pd_eq_of_eventuallyEq (hev.mono fun z hz => pd2_comm hz b c) d

theorem pd3_s23 {f : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 3 f y) (b c d : Fin 4) :
    pd2 (pd f b) c d y = pd2 (pd f b) d c y :=
  pd2_comm (contDiffAt_pd2' hf b) c d

theorem pd2_sub_at {f g : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (c d : Fin 4) :
    pd2 (fun z => f z - g z) c d y = pd2 f c d y - pd2 g c d y := by
  have hev : pd (fun z => f z - g z) c =ᶠ[𝓝 y] fun z => pd f c z - pd g c z := by
    filter_upwards [ev_cd2 hf, ev_cd2 hg] with z hfz hgz
    exact pd_sub (hfz.differentiableAt (by simp)) (hgz.differentiableAt (by simp)) c
  show pd (pd (fun z => f z - g z) c) d y = pd (pd f c) d y - pd (pd g c) d y
  rw [pd_eq_of_eventuallyEq hev d, pd_sub (differentiableAt_pd hf c) (differentiableAt_pd hg c)]

theorem pd2_gshift {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {ξ : Pt → Pt} {y : Pt}
    (hγ : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y) (hξ : ∀ a, ContDiffAt ℝ 3 (fun z => ξ z a) y)
    (a b c d : Fin 4) : pd2 (fun z => gshift γ ξ z a b) c d y = pd2 (fun z => γ z a b) c d y
      - pd2 (pd (fun w => ξ w a) b) c d y - pd2 (pd (fun w => ξ w b) a) c d y := by
  have e : (fun z => gshift γ ξ z a b) = fun z => (γ z a b - pd (fun w => ξ w a) b z) - pd (fun w => ξ w b) a z := by
    funext z; simp [gshift]
  have hA : ∀ a b, ContDiffAt ℝ 2 (pd (fun w => ξ w a) b) y := fun a b => contDiffAt_pd2' (hξ a) b
  rw [e, pd2_sub_at ((hγ a b).sub (hA a b)) (hA b a), pd2_sub_at (hγ a b) (hA a b)]

theorem eq5_ii {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {ξ : Pt → Pt} {y : Pt}
    (hγ : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y) (hξ : ∀ a, ContDiffAt ℝ 3 (fun z => ξ z a) y) (μ ν : Fin 4) :
    lhs2a (gshift γ ξ) μ ν y = lhs2a γ μ ν y := by
  simp only [lhs2a, pd2_gshift hγ hξ]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine sum_eq_zero fun α _ => ?_
  have e1 := pd3_s12 (hξ μ) ν α α
  have e2 := pd3_s12 (hξ ν) μ α α
  have e3 := (pd3_s23 (hξ α) μ ν α).trans (pd3_s12 (hξ α) μ α ν)
  have e4 := ((pd3_s23 (hξ α) ν μ α).trans (pd3_s12 (hξ α) ν α μ)).trans (pd3_s23 (hξ α) α ν μ)
  linear_combination -e1 - e2 + e3 + e4

theorem eq5_iii {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {ξ : Pt → Pt} {y : Pt}
    (hγ : ∀ a b, ContDiffAt ℝ 1 (fun z => γ z a b) y) (hξ : ∀ a, ContDiffAt ℝ 2 (fun z => ξ z a) y) (μ : Fin 4) :
    div5 (prime3 (gshift γ ξ)) μ y = div5 (prime3 γ) μ y - ∑ α, pd2 (fun z => ξ z μ) α α y := by
  have hdγ : ∀ a b, DifferentiableAt ℝ (fun z => γ z a b) y := fun a b => (hγ a b).differentiableAt (by simp)
  have hdA : ∀ a b, DifferentiableAt ℝ (pd (fun w => ξ w a) b) y := fun a b => differentiableAt_pd (hξ a) b
  have hdP : ∀ a b, DifferentiableAt ℝ (fun z => prime3 γ z a b) y := fun a b => by
    simp only [prime3, of_apply]
    exact (hdγ a b).sub ((DifferentiableAt.fun_sum fun α _ => hdγ α α).const_mul _)
  have e : ∀ α, (fun z => prime3 (gshift γ ξ) z μ α) = fun z => prime3 γ z μ α
      - pd (fun w => ξ w μ) α z - pd (fun w => ξ w α) μ z + delta μ α * ∑ β, pd (fun w => ξ w β) β z := by
    intro α; funext z
    simp only [prime3, gshift, of_apply, Fin.sum_univ_four]; ring
  have hp : ∀ α, pd (fun z => prime3 (gshift γ ξ) z μ α) α y = pd (fun z => prime3 γ z μ α) α y
      - pd2 (fun w => ξ w μ) α α y - pd2 (fun w => ξ w α) μ α y
      + delta μ α * ∑ β, pd2 (fun w => ξ w β) β α y := by
    intro α
    have h1 : DifferentiableAt ℝ (fun z => prime3 γ z μ α - pd (fun w => ξ w μ) α z) y := (hdP μ α).sub (hdA μ α)
    have h2 : DifferentiableAt ℝ
        (fun z => prime3 γ z μ α - pd (fun w => ξ w μ) α z - pd (fun w => ξ w α) μ z) y := h1.sub (hdA α μ)
    have h3 : DifferentiableAt ℝ (fun z => ∑ β, pd (fun w => ξ w β) β z) y :=
      DifferentiableAt.fun_sum fun β _ => hdA β β
    have h4 : DifferentiableAt ℝ (fun z => delta μ α * ∑ β, pd (fun w => ξ w β) β z) y := h3.const_mul _
    rw [e α, pd_add h2 h4, pd_sub h1 (hdA α μ), pd_sub (hdP μ α) (hdA μ α), pd_const_mul h3,
      pd_sum fun β => hdA β β]
    rfl
  have hS : ∀ α β : Fin 4, pd2 (fun w => ξ w α) β α y = pd2 (fun w => ξ w α) α β y :=
    fun α β => pd2_comm (hξ α) β α
  simp only [div5, hp]
  fin_cases μ <;> simp [delta, Fin.sum_univ_four, hS] <;> ring

theorem pd_xiX (a b : Fin 4) (z : Pt) : pd (fun w => xiX w a) b z = if a = 0 ∧ b = 0 then z 0 / 2 else 0 := by
  by_cases ha : a = 0
  · subst ha
    have e : (fun w => xiX w 0) = fun w : Pt => (1 / 4) * w 0 ^ 2 := by funext w; simp [xiX]; ring
    rw [e, pd_cmul, pd_sq_coord]
    by_cases hb : b = 0 <;> simp [hb, eq_comm]; ring
  · have e : (fun w => xiX w a) = fun _ : Pt => (0 : ℝ) := by
      funext w; fin_cases a <;> simp_all [xiX]
    rw [e, pd_const]; simp [ha]

/-- The field h_23 = h_32 = x₁² (all other components 0): `gshift hCtl xiX`. -/
noncomputable def hQ : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then z 0 ^ 2 else 0

theorem gshift_hCtl : gshift hCtl xiX = hQ := by
  funext z; ext a b
  simp only [gshift, of_apply, pd_xiX, hCtl, hQ]
  fin_cases a <;> fin_cases b <;> simp
  ring

theorem pd_sq0 (c : Fin 4) (y : Pt) : pd (fun z : Pt => z 0 ^ 2) c y = if c = 0 then 2 * y 0 else 0 := by
  rw [pd_sq_coord]; by_cases hc : c = 0 <;> simp [hc, eq_comm]

theorem prime3_hQ : prime3 hQ = hQ := by
  funext z; ext a b; simp [prime3, hQ, Fin.sum_univ_four]

theorem pd_hQ (a b c : Fin 4) (y : Pt) :
    pd (fun z => hQ z a b) c y = if ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ c = 0 then 2 * y 0 else 0 := by
  by_cases hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  · have e : (fun z => hQ z a b) = fun z : Pt => z 0 ^ 2 := by funext z; simp [hQ, hab]
    rw [e, pd_sq0]; by_cases hc : c = 0 <;> simp [hab, hc]
  · have e : (fun z => hQ z a b) = fun _ : Pt => (0 : ℝ) := by funext z; simp [hQ, hab]
    rw [e, pd_const]; simp [hab]

theorem pd2_hQ (a b c d : Fin 4) (y : Pt) :
    pd2 (fun z => hQ z a b) c d y = if ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ c = 0 ∧ d = 0 then 2 else 0 := by
  by_cases hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  · have e : (fun z => hQ z a b) = fun z : Pt => z 0 ^ 2 := by funext z; simp [hQ, hab]
    rw [e, pd2_sq0]; simp [hab]
  · have e : (fun z => hQ z a b) = fun _ : Pt => (0 : ℝ) := by funext z; simp [hQ, hab]
    rw [e, pd2_zero]; simp [hab]

theorem div5_prime3_hCtl (y : Pt) : div5 (prime3 hCtl) 0 y = 1 / 2 := by
  have e0 : (fun z => prime3 hCtl z 0 0) = fun z : Pt => (1 / 2) * z 0 := by
    funext z; simp [prime3, hCtl, Fin.sum_univ_four, delta]; ring
  have e : ∀ α : Fin 4, α ≠ 0 → (fun z => prime3 hCtl z 0 α) = fun _ : Pt => (0 : ℝ) := by
    intro α hα; funext z; fin_cases α <;> simp_all [prime3, hCtl, delta]
  simp only [div5, Fin.sum_univ_four]
  rw [e0, e 1 (by decide), e 2 (by decide), e 3 (by decide), pd_cmul, pd_coord']
  simp [pd_const]

theorem eq5 : Eq5 := by
  refine ⟨fun γ ξ y hγ hξ => ⟨eq5_zero γ ξ y hξ, eq5_i hγ hξ⟩, fun γ ξ y hγ hξ => eq5_ii hγ hξ,
    fun γ ξ y hγ hξ => eq5_iii hγ hξ, fun γ ξ y hγ hξ h μ => ?_, div5_prime3_hCtl, ?_, ?_⟩
  · rw [eq5_iii hγ hξ, h μ, sub_self]
  · intro y μ
    rw [gshift_hCtl, prime3_hQ]
    simp only [div5, pd_hQ, Fin.sum_univ_four]
    fin_cases μ <;> simp
  · intro y
    rw [gshift_hCtl]
    simp [lhs2a, pd2_hQ]

/-! ## (2a): the first-order part of (2) along (1) -/

theorem inv_gamFam0 (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt) : (gamFam γ 0 z)⁻¹ = -1 := by
  simp only [gamFam, zero_smul, add_zero]
  exact Matrix.inv_eq_right_inv (by simp)

theorem det_gamFam0 (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt) : (gamFam γ 0 z).det ≠ 0 := by
  simp [gamFam, Matrix.det_neg]

theorem pd_gamFam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (a b c : Fin 4) (y : Pt) :
    pd (fun z => gamFam γ ε z a b) c y = ε * pd (fun z => γ z a b) c y := by
  have e : (fun z => gamFam γ ε z a b) = fun z => -(if a = b then (1 : ℝ) else 0) + ε * γ z a b :=
    funext fun z => gamFam_apply γ ε z a b
  rw [e]
  simp only [pd, fderiv_const_add]
  exact pd_cmul ε (fun z => γ z a b) c y

theorem br_gamFam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (μ ν α : Fin 4) (y : Pt) :
    br (gamFam γ ε) μ ν α y = ε * br γ μ ν α y := by
  simp only [br, pd_gamFam]; ring

/-- {μν, σ} along (1) is ε times Σ_α (g_ε)^{σα} [μν, α] of γ. -/
noncomputable def CF (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ : Fin 4) (z : Pt) (ε : ℝ) : ℝ :=
  ∑ α, (gamFam γ ε z)⁻¹ σ α * br γ μ ν α z

theorem chr_gamFam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (μ ν σ : Fin 4) (z : Pt) :
    chr (gamFam γ ε) μ ν σ z = ε * CF γ μ ν σ z ε := by
  simp only [chr, br_gamFam, CF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem chr_gamFam0 (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ : Fin 4) : chr (gamFam γ 0) μ ν σ = fun _ => 0 :=
  funext fun z => by rw [chr_gamFam, zero_mul]

theorem CF_zero (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ : Fin 4) (z : Pt) : CF γ μ ν σ z 0 = -br γ μ ν σ z := by
  simp only [CF, inv_gamFam0]
  fin_cases σ <;> simp [Matrix.one_apply]

theorem contAt_inv_gamFam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (σ α : Fin 4) :
    ContinuousAt (fun ε => (gamFam γ ε y)⁻¹ σ α) 0 := by
  have hF : ∀ i j, ContDiffAt ℝ 0 (fun ε : ℝ => gamFam γ ε y i j) 0 := fun i j => by
    simp only [gamFam_apply]; fun_prop
  exact (contDiffAt_inv4 hF (det_gamFam0 γ y) σ α).continuousAt

theorem contAt_CF (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ : Fin 4) (y : Pt) : ContinuousAt (CF γ μ ν σ y) 0 := by
  unfold CF
  exact contAt_sum _ fun α => (contAt_inv_gamFam γ y σ α).mul continuousAt_const

/-- ∂/∂x_c of Σ_α (g_ε)^{σα} [μν, α] of γ at y is continuous in ε at 0, for γ C² at y. -/
theorem contAt_pdCF (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (μ ν σ c : Fin 4) : ContinuousAt (fun ε => pd (fun z => CF γ μ ν σ z ε) c y) 0 := by
  have hF : ∀ i j, ContDiffAt ℝ 1 (fun q : ℝ × Pt => gamFam γ q.1 q.2 i j) (0, y) := fun i j => by
    simp only [gamFam_apply]
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × Pt => γ q.2 i j) (0, y) :=
      ((hC i j).of_le (by norm_num)).comp (0, y) contDiffAt_snd
    exact contDiffAt_const.add (contDiffAt_fst.mul h1)
  have hd : (gamFam γ (0, y).1 (0, y).2).det ≠ 0 := by
    show (gamFam γ 0 y).det ≠ 0
    exact det_gamFam0 γ y
  have hb : ∀ β, ContDiffAt ℝ 1 (fun q : ℝ × Pt => br γ μ ν β q.2) (0, y) := fun β =>
    ContDiffAt.comp (g := br γ μ ν β) (f := Prod.snd) (0, y) (contDiffAt_br1 hC μ ν β) contDiffAt_snd
  have hU : ContDiffAt ℝ 1 (Function.uncurry fun (ε : ℝ) (z : Pt) => CF γ μ ν σ z ε) (0, y) := by
    show ContDiffAt ℝ 1 (fun q : ℝ × Pt => ∑ β, (gamFam γ q.1 q.2)⁻¹ σ β * br γ μ ν β q.2) (0, y)
    exact ContDiffAt.sum fun β _ =>
      (contDiffAt_inv4 (F := fun q : ℝ × Pt => gamFam γ q.1 q.2) hF hd σ β).mul (hb β)
  have hD : ContDiffAt ℝ 0 (fun ε => fderiv ℝ (fun z => CF γ μ ν σ z ε) ((fun _ : ℝ => y) ε)) 0 :=
    hU.fderiv contDiffAt_const (by norm_num)
  exact hD.continuousAt.clm_apply continuousAt_const

theorem lhs2_gamFam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) (ε : ℝ) :
    lhs2 (gamFam γ ε) μ ν y = ε * (-(∑ α, pd (fun z => CF γ μ ν α z ε) α y)
      + ∑ α, pd (fun z => CF γ μ α α z ε) ν y
      + ε * (∑ α, ∑ β, CF γ μ α β y ε * CF γ ν β α y ε - ∑ α, ∑ β, CF γ μ ν α y ε * CF γ α β β y ε)) := by
  have hp : ∀ a b c d, pd (chr (gamFam γ ε) a b c) d y = ε * pd (fun z => CF γ a b c z ε) d y := by
    intro a b c d
    have e : chr (gamFam γ ε) a b c = fun z => ε * CF γ a b c z ε := funext fun z => chr_gamFam γ ε a b c z
    rw [e, pd_cmul]
  simp only [lhs2, hp, chr_gamFam, Fin.sum_univ_four]
  ring

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_lhs2 (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (μ ν : Fin 4) : HasDerivAt (fun ε => lhs2 (gamFam γ ε) μ ν y)
      (-(∑ α, pd (fun z => CF γ μ ν α z 0) α y) + ∑ α, pd (fun z => CF γ μ α α z 0) ν y) 0 := by
  have hc : ContinuousAt (fun ε => -(∑ α, pd (fun z => CF γ μ ν α z ε) α y) + ∑ α, pd (fun z => CF γ μ α α z ε) ν y
      + ε * (∑ α, ∑ β, CF γ μ α β y ε * CF γ ν β α y ε - ∑ α, ∑ β, CF γ μ ν α y ε * CF γ α β β y ε)) 0 := by
    have hq : ∀ a b c d e f, ContinuousAt (fun ε => CF γ a b c y ε * CF γ d e f y ε) 0 := fun a b c d e f =>
      (contAt_CF γ a b c y).fun_mul (contAt_CF γ d e f y)
    have h1 : ContinuousAt (fun ε => ∑ α, pd (fun z => CF γ μ ν α z ε) α y) 0 :=
      contAt_sum _ fun α => contAt_pdCF γ y hC μ ν α α
    have h2 : ContinuousAt (fun ε => ∑ α, pd (fun z => CF γ μ α α z ε) ν y) 0 :=
      contAt_sum _ fun α => contAt_pdCF γ y hC μ α α ν
    have h3 : ContinuousAt (fun ε => ∑ α, ∑ β, CF γ μ α β y ε * CF γ ν β α y ε) 0 :=
      contAt_sum _ fun α => contAt_sum _ fun β => hq μ α β ν β α
    have h4 : ContinuousAt (fun ε => ∑ α, ∑ β, CF γ μ ν α y ε * CF γ α β β y ε) 0 :=
      contAt_sum _ fun α => contAt_sum _ fun β => hq μ ν α α β β
    have h5 : ContinuousAt (fun ε : ℝ => ε) 0 := continuousAt_id
    exact (h1.fun_neg.fun_add h2).fun_add (h5.fun_mul (h3.fun_sub h4))
  have := hasDerivAt_of_eq_mul (fun ε => lhs2_gamFam γ y μ ν ε) hc
  simpa using this

theorem pd_CF0 (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ c : Fin 4) (y : Pt) :
    pd (fun z => CF γ μ ν σ z 0) c y = -pd (br γ μ ν σ) c y := by
  have e : (fun z => CF γ μ ν σ z 0) = fun z => -br γ μ ν σ z := funext fun z => CF_zero γ μ ν σ z
  rw [e, pd_neg]

theorem pd_br (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (μ ν α c : Fin 4) : pd (br γ μ ν α) c y = 1 / 2 * (pd2 (fun z => γ z μ α) ν c y + pd2 (fun z => γ z ν α) μ c y
      - pd2 (fun z => γ z μ ν) α c y) := by
  have hd : ∀ a b d, DifferentiableAt ℝ (pd (fun z => γ z a b) d) y := fun a b d => differentiableAt_pd (hC a b) d
  have h1 : DifferentiableAt ℝ (fun x => pd (fun z => γ z μ α) ν x + pd (fun z => γ z ν α) μ x) y :=
    (hd μ α ν).add (hd ν α μ)
  have e : br γ μ ν α = fun x => 1 / 2 * (pd (fun z => γ z μ α) ν x + pd (fun z => γ z ν α) μ x
      - pd (fun z => γ z μ ν) α x) := rfl
  rw [e, pd_cmul, pd_sub h1 (hd μ ν α), pd_add (hd μ α ν) (hd ν α μ)]
  rfl

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_rhs2 (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (μ ν : Fin 4) : HasDerivAt (fun ε => rhs2 (gamFam γ ε) κ (fun a b z => ε * T a b z) μ ν y)
      (-(1 / 2) * rhs2a κ T μ ν y) 0 := by
  have e : ∀ ε, rhs2 (gamFam γ ε) κ (fun a b z => ε * T a b z) μ ν y
      = ε * (-κ * (T μ ν y - 1 / 2 * gamFam γ ε y μ ν * ∑ α, ∑ β, (gamFam γ ε y)⁻¹ α β * T α β y)) := by
    intro ε; simp only [rhs2, scalarT, Fin.sum_univ_four]; ring
  have hg : ContinuousAt (fun ε => gamFam γ ε y μ ν) 0 := by simp only [gamFam_apply]; fun_prop
  have hc : ContinuousAt
      (fun ε => -κ * (T μ ν y - 1 / 2 * gamFam γ ε y μ ν * ∑ α, ∑ β, (gamFam γ ε y)⁻¹ α β * T α β y)) 0 := by
    have h1 : ∀ α β, ContinuousAt (fun ε => (gamFam γ ε y)⁻¹ α β * T α β y) 0 := fun α β =>
      (contAt_inv_gamFam γ y α β).fun_mul continuousAt_const
    have h2 : ContinuousAt (fun ε => ∑ α, ∑ β, (gamFam γ ε y)⁻¹ α β * T α β y) 0 :=
      contAt_sum _ fun α => contAt_sum _ fun β => h1 α β
    exact continuousAt_const.fun_mul (continuousAt_const.fun_sub ((continuousAt_const.fun_mul hg).fun_mul h2))
  convert hasDerivAt_of_eq_mul e hc using 1
  simp only [inv_gamFam0, gamFam_apply, rhs2a, delta, of_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp <;> ring

theorem eq2a : Eq2a := by
  intro γ y hC κ T μ ν
  have hL := hasDerivAt_lhs2 γ y hC μ ν
  have hLv : -(∑ α, pd (fun z => CF γ μ ν α z 0) α y) + ∑ α, pd (fun z => CF γ μ α α z 0) ν y
      = -(1 / 2) * lhs2a γ μ ν y := by
    simp only [pd_CF0, pd_br γ y hC, lhs2a, Fin.sum_univ_four]; ring
  rw [hLv] at hL
  have hR := hasDerivAt_rhs2 γ y κ T μ ν
  refine ⟨⟨?_, ?_⟩, hL, hR, ⟨fun ⟨D, h1, h2⟩ => ?_, fun h => ⟨_, hL, by rw [h]; exact hR⟩⟩⟩
  · simp [lhs2, chr_gamFam0, pd_const]
  · simp [rhs2, scalarT]
  · have e1 := h1.unique hL
    have e2 := h2.unique hR
    linarith

/-! ## Further lemmas -/

/-! ## (2a) in real time: the first-order part of (2) about the field (4) of 1916 -/

/-- The weights −η_αα of the field (4) of 1916, η = diag(−1, −1, −1, 1): 1 for space, −1 for x₄. -/
noncomputable def sgn4 (α : Fin 4) : ℝ := if α = 3 then -1 else 1

/-- The left side of (2a) about the field (4) of 1916 with a real time x₄: Σ_α s_α (∂²γ_μν/∂x_α² + ∂²γ_αα/∂x_μ∂x_ν
− ∂²γ_μα/∂x_ν∂x_α − ∂²γ_να/∂x_μ∂x_α), s = (1, 1, 1, −1); its first term is (∂₁² + ∂₂² + ∂₃² − ∂₄²)γ_μν. -/
noncomputable def lhs2aR (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  ∑ α, sgn4 α * (pd2 (fun z => γ z μ ν) α α y + pd2 (fun z => γ z α α) μ ν y
    - pd2 (fun z => γ z μ α) ν α y - pd2 (fun z => γ z ν α) μ α y)

/-- The right side of (2a) about the field (4) of 1916: 2κ(T_μν − ½ η_μν Σ_α η_αα T_αα). -/
noncomputable def rhs2aR (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  2 * κ * (T μ ν y - 1 / 2 * flatMetric y μ ν * ∑ α, flatMetric y α α * T α α y)

/-- {μν, σ} along (4) + ε γ is ε times Σ_α (g_ε)^{σα} [μν, α] of γ. -/
noncomputable def CFR (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ : Fin 4) (z : Pt) (ε : ℝ) : ℝ :=
  ∑ α, (gfam γ ε z)⁻¹ σ α * br γ μ ν α z

theorem chr_gfam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (μ ν σ : Fin 4) (z : Pt) :
    chr (gfam γ ε) μ ν σ z = ε * CFR γ μ ν σ z ε := by
  simp only [chr, br_gfam, CFR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem chr_gfam0 (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ : Fin 4) : chr (gfam γ 0) μ ν σ = fun _ => 0 :=
  funext fun z => by rw [chr_gfam, zero_mul]

theorem CFR_zero (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ : Fin 4) (z : Pt) :
    CFR γ μ ν σ z 0 = -sgn4 σ * br γ μ ν σ z := by
  simp only [CFR, gfam_zero, flat_inv]
  fin_cases σ <;> simp [flat_apply, sgn4]

theorem contAt_inv_gfam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (σ α : Fin 4) :
    ContinuousAt (fun ε => (gfam γ ε y)⁻¹ σ α) 0 := by
  have hF : ∀ i j, ContDiffAt ℝ 0 (fun ε : ℝ => gfam γ ε y i j) 0 := fun i j => by
    simp only [gfam_apply]; fun_prop
  have hd : (gfam γ 0 y).det ≠ 0 := by rw [gfam_zero]; exact det_flat y
  exact (contDiffAt_inv4 hF hd σ α).continuousAt

theorem contAt_CFR (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ : Fin 4) (y : Pt) :
    ContinuousAt (CFR γ μ ν σ y) 0 := by
  unfold CFR
  exact contAt_sum _ fun α => (contAt_inv_gfam γ y σ α).mul continuousAt_const

theorem contAt_pdCFR (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (μ ν σ c : Fin 4) : ContinuousAt (fun ε => pd (fun z => CFR γ μ ν σ z ε) c y) 0 := by
  have hF : ∀ i j, ContDiffAt ℝ 1 (fun q : ℝ × Pt => gfam γ q.1 q.2 i j) (0, y) := fun i j => by
    simp only [gfam_apply]
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × Pt => γ q.2 i j) (0, y) :=
      ((hC i j).of_le (by norm_num)).comp (0, y) contDiffAt_snd
    exact contDiffAt_const.add (contDiffAt_fst.mul h1)
  have hd : (gfam γ (0, y).1 (0, y).2).det ≠ 0 := by
    show (gfam γ 0 y).det ≠ 0
    rw [gfam_zero]; exact det_flat y
  have hb : ∀ β, ContDiffAt ℝ 1 (fun q : ℝ × Pt => br γ μ ν β q.2) (0, y) := fun β =>
    ContDiffAt.comp (g := br γ μ ν β) (f := Prod.snd) (0, y) (contDiffAt_br1 hC μ ν β) contDiffAt_snd
  have hU : ContDiffAt ℝ 1 (Function.uncurry fun (ε : ℝ) (z : Pt) => CFR γ μ ν σ z ε) (0, y) := by
    show ContDiffAt ℝ 1 (fun q : ℝ × Pt => ∑ β, (gfam γ q.1 q.2)⁻¹ σ β * br γ μ ν β q.2) (0, y)
    exact ContDiffAt.sum fun β _ =>
      (contDiffAt_inv4 (F := fun q : ℝ × Pt => gfam γ q.1 q.2) hF hd σ β).mul (hb β)
  have hD : ContDiffAt ℝ 0 (fun ε => fderiv ℝ (fun z => CFR γ μ ν σ z ε) ((fun _ : ℝ => y) ε)) 0 :=
    hU.fderiv contDiffAt_const (by norm_num)
  exact hD.continuousAt.clm_apply continuousAt_const

theorem lhs2_gfam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) (ε : ℝ) :
    lhs2 (gfam γ ε) μ ν y = ε * (-(∑ α, pd (fun z => CFR γ μ ν α z ε) α y)
      + ∑ α, pd (fun z => CFR γ μ α α z ε) ν y
      + ε * (∑ α, ∑ β, CFR γ μ α β y ε * CFR γ ν β α y ε - ∑ α, ∑ β, CFR γ μ ν α y ε * CFR γ α β β y ε)) := by
  have hp : ∀ a b c d, pd (chr (gfam γ ε) a b c) d y = ε * pd (fun z => CFR γ a b c z ε) d y := by
    intro a b c d
    have e : chr (gfam γ ε) a b c = fun z => ε * CFR γ a b c z ε := funext fun z => chr_gfam γ ε a b c z
    rw [e, pd_cmul]
  simp only [lhs2, hp, chr_gfam, Fin.sum_univ_four]
  ring

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_lhs2R (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt)
    (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y) (μ ν : Fin 4) :
    HasDerivAt (fun ε => lhs2 (gfam γ ε) μ ν y)
      (-(∑ α, pd (fun z => CFR γ μ ν α z 0) α y) + ∑ α, pd (fun z => CFR γ μ α α z 0) ν y) 0 := by
  have hc : ContinuousAt (fun ε => -(∑ α, pd (fun z => CFR γ μ ν α z ε) α y) + ∑ α, pd (fun z => CFR γ μ α α z ε) ν y
      + ε * (∑ α, ∑ β, CFR γ μ α β y ε * CFR γ ν β α y ε - ∑ α, ∑ β, CFR γ μ ν α y ε * CFR γ α β β y ε)) 0 := by
    have hq : ∀ a b c d e f, ContinuousAt (fun ε => CFR γ a b c y ε * CFR γ d e f y ε) 0 := fun a b c d e f =>
      (contAt_CFR γ a b c y).fun_mul (contAt_CFR γ d e f y)
    have h1 : ContinuousAt (fun ε => ∑ α, pd (fun z => CFR γ μ ν α z ε) α y) 0 :=
      contAt_sum _ fun α => contAt_pdCFR γ y hC μ ν α α
    have h2 : ContinuousAt (fun ε => ∑ α, pd (fun z => CFR γ μ α α z ε) ν y) 0 :=
      contAt_sum _ fun α => contAt_pdCFR γ y hC μ α α ν
    have h3 : ContinuousAt (fun ε => ∑ α, ∑ β, CFR γ μ α β y ε * CFR γ ν β α y ε) 0 :=
      contAt_sum _ fun α => contAt_sum _ fun β => hq μ α β ν β α
    have h4 : ContinuousAt (fun ε => ∑ α, ∑ β, CFR γ μ ν α y ε * CFR γ α β β y ε) 0 :=
      contAt_sum _ fun α => contAt_sum _ fun β => hq μ ν α α β β
    have h5 : ContinuousAt (fun ε : ℝ => ε) 0 := continuousAt_id
    exact (h1.fun_neg.fun_add h2).fun_add (h5.fun_mul (h3.fun_sub h4))
  have := hasDerivAt_of_eq_mul (fun ε => lhs2_gfam γ y μ ν ε) hc
  simpa using this

theorem pd_CFR0 (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ c : Fin 4) (y : Pt) :
    pd (fun z => CFR γ μ ν σ z 0) c y = -sgn4 σ * pd (br γ μ ν σ) c y := by
  have e : (fun z => CFR γ μ ν σ z 0) = fun z => -sgn4 σ * br γ μ ν σ z := funext fun z => CFR_zero γ μ ν σ z
  rw [e, pd_cmul]

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_rhs2R (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (μ ν : Fin 4) : HasDerivAt (fun ε => rhs2 (gfam γ ε) κ (fun a b z => ε * T a b z) μ ν y)
      (-(1 / 2) * rhs2aR κ T μ ν y) 0 := by
  have e : ∀ ε, rhs2 (gfam γ ε) κ (fun a b z => ε * T a b z) μ ν y
      = ε * (-κ * (T μ ν y - 1 / 2 * gfam γ ε y μ ν * ∑ α, ∑ β, (gfam γ ε y)⁻¹ α β * T α β y)) := by
    intro ε; simp only [rhs2, scalarT, Fin.sum_univ_four]; ring
  have hg : ContinuousAt (fun ε => gfam γ ε y μ ν) 0 := by simp only [gfam_apply]; fun_prop
  have hc : ContinuousAt
      (fun ε => -κ * (T μ ν y - 1 / 2 * gfam γ ε y μ ν * ∑ α, ∑ β, (gfam γ ε y)⁻¹ α β * T α β y)) 0 := by
    have h1 : ∀ α β, ContinuousAt (fun ε => (gfam γ ε y)⁻¹ α β * T α β y) 0 := fun α β =>
      (contAt_inv_gfam γ y α β).fun_mul continuousAt_const
    have h2 : ContinuousAt (fun ε => ∑ α, ∑ β, (gfam γ ε y)⁻¹ α β * T α β y) 0 :=
      contAt_sum _ fun α => contAt_sum _ fun β => h1 α β
    exact continuousAt_const.fun_mul (continuousAt_const.fun_sub ((continuousAt_const.fun_mul hg).fun_mul h2))
  convert hasDerivAt_of_eq_mul e hc using 1
  simp only [gfam_zero, flat_inv, rhs2aR, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [flat_apply] <;> ring

/-- (2a) in real time (leg 39): along g = (4) + ε γ of 1916 (x₄ the real time, leg 37's `gfam`) with the source ε T,
both sides of (2) vanish at ε = 0, their first-order parts are −½ times the two sides of `lhs2aR`, `rhs2aR`, and (2)
holds in first order exactly when Σ_α s_α (…) = 2κ(T_μν − ½ η_μν Σ_α η_αα T_αα), whose first term is the wave operator
∂₁² + ∂₂² + ∂₃² − ∂₄² applied to γ_μν. -/
theorem eq2a_real (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4) :
    (lhs2 (gfam γ 0) μ ν y = 0 ∧ rhs2 (gfam γ 0) κ (fun a b z => 0 * T a b z) μ ν y = 0)
    ∧ HasDerivAt (fun ε => lhs2 (gfam γ ε) μ ν y) (-(1 / 2) * lhs2aR γ μ ν y) 0
    ∧ HasDerivAt (fun ε => rhs2 (gfam γ ε) κ (fun a b z => ε * T a b z) μ ν y) (-(1 / 2) * rhs2aR κ T μ ν y) 0
    ∧ ((∃ D, HasDerivAt (fun ε => lhs2 (gfam γ ε) μ ν y) D 0
          ∧ HasDerivAt (fun ε => rhs2 (gfam γ ε) κ (fun a b z => ε * T a b z) μ ν y) D 0)
        ↔ lhs2aR γ μ ν y = rhs2aR κ T μ ν y) := by
  have hL := hasDerivAt_lhs2R γ y hC μ ν
  have hLv : -(∑ α, pd (fun z => CFR γ μ ν α z 0) α y) + ∑ α, pd (fun z => CFR γ μ α α z 0) ν y
      = -(1 / 2) * lhs2aR γ μ ν y := by
    simp only [pd_CFR0, pd_br γ y hC, lhs2aR, sgn4, Fin.sum_univ_four]; norm_num; ring
  rw [hLv] at hL
  have hR := hasDerivAt_rhs2R γ y κ T μ ν
  refine ⟨⟨?_, ?_⟩, hL, hR, ⟨fun ⟨D, h1, h2⟩ => ?_, fun h => ⟨_, hL, by rw [h]; exact hR⟩⟩⟩
  · simp [lhs2, chr_gfam0, pd_const]
  · simp [rhs2, scalarT]
  · have e1 := h1.unique hL
    have e2 := h2.unique hR
    linarith

/-! ## The control of (6) violates (5) -/

theorem div5_hSq (y : Pt) : div5 hSq 0 y = 2 * y 0 := by
  have e : ∀ α : Fin 4, (fun z => hSq z 0 α) = fun z : Pt => if α = 0 then z 0 ^ 2 else 0 := fun α => by
    funext z; by_cases h : α = 0 <;> simp [hSq, h]
  simp only [div5, e, Fin.sum_univ_four]
  simp [pd_sq0, pd_const]

/-- `hSq` (γ′_11 = x₁²) violates (5) near every point: `Eq6`'s hypothesis fails for it everywhere. -/
theorem hSq_not5 (y : Pt) : ¬ ∀ᶠ z in 𝓝 y, ∀ μ, div5 hSq μ z = 0 := by
  intro h
  have h0 : (fun z : Pt => z 0) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := h.mono fun z hz => by
    have := hz 0; rw [div5_hSq] at this; simp only; linarith
  have h1 := pd_eq_of_eventuallyEq h0 0
  rw [pd_coord', pd_const] at h1
  simp at h1

/-! ## (1) with a real time -/

/-- With x₄ the real time, x = Λx′ keeps the field (4) of 1916, η = diag(−1, −1, −1, 1), exactly when Λᵀ η Λ = η. -/
theorem eq1_real_ii (Λ : Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) :
    Einstein1915.Nov11.gpull flatMetric (linMap Λ) y = flatMetric y ↔ Λᵀ * flatMetric 0 * Λ = flatMetric 0 := by
  simp only [Einstein1915.Nov11.gpull, jac_linMap]; rfl

/-- For such Λ, x = Λx′ carries (4) + ε γ into (4) + ε Λᵀ γ(Λx′) Λ, the law of a tensor of rank two. -/
theorem eq1_real_iii (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : Λᵀ * flatMetric 0 * Λ = flatMetric 0)
    (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (y : Pt) :
    Einstein1915.Nov11.gpull (gfam γ ε) (linMap Λ) y = gfam (fun z => Λᵀ * γ (Λ *ᵥ z) * Λ) ε y := by
  simp only [Einstein1915.Nov11.gpull, jac_linMap, gfam, linMap]
  rw [Matrix.mul_add, Matrix.add_mul, show flatMetric (Λ *ᵥ y) = flatMetric 0 from rfl, hΛ, Matrix.mul_smul,
    Matrix.smul_mul]
  rfl

/-- The boost with v = 3/5 along x₁, real time: x₁ = (5x₁′ + 3x₄′)/4, x₄ = (3x₁′ + 5x₄′)/4. -/
noncomputable def boostR : Matrix (Fin 4) (Fin 4) ℝ :=
  !![5 / 4, 0, 0, 3 / 4; 0, 1, 0, 0; 0, 0, 1, 0; 3 / 4, 0, 0, 5 / 4]

/-- The boost keeps the field (4) and is not one of the substitutions of `Eq1` (ii), (iii): ΛᵀΛ ≠ 1. -/
theorem boostR_keeps : boostRᵀ * flatMetric 0 * boostR = flatMetric 0 ∧ boostRᵀ * boostR ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [boostR, flatMetric, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · have := congrFun (congrFun h 0) 0
    simp [boostR, Matrix.mul_apply, Fin.sum_univ_four] at this
    norm_num at this

/-- The same boost in the coordinates x₁, x₂, x₃, x₄ = it: x₁ = (5/4)x₁′ − (3i/4)x₄′, x₄ = (3i/4)x₁′ + (5/4)x₄′. -/
noncomputable def boostC : Matrix (Fin 4) (Fin 4) ℂ :=
  !![5 / 4, 0, 0, -(3 / 4) * Complex.I; 0, 1, 0, 0; 0, 0, 1, 0; (3 / 4) * Complex.I, 0, 0, 5 / 4]

/-- `boostC` is `boostR` carried to x₄ = it (conjugation by diag(1, 1, 1, i)), and it is complex orthogonal,
ΛᵀΛ = 1: the print's Lorentz transformations are the complex Λ with ΛᵀΛ = 1, which `Eq1`'s real Λ do not reach
except for the rotations of space and the reflections. -/
theorem boostC_eq_orth :
    boostC = Matrix.diagonal ![1, 1, 1, Complex.I] * boostR.map (↑) * Matrix.diagonal ![1, 1, 1, -Complex.I]
    ∧ boostCᵀ * boostC = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [boostC, boostR, Matrix.mul_apply, Matrix.diagonal_apply] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [boostC, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
      simp [Complex.I_sq] <;> norm_num

/-! ## The source under x = x′ + ε ξ(x′) -/

/-- The source ε T_μν, a covariant tensor, has under x = x′ + ε ξ(x′) the first-order part T_ab: in first order
the substitution leaves the right side of (2a) unchanged. -/
theorem src_shift {T : Fin 4 → Fin 4 → Pt → ℝ} {ξ : Pt → Pt} {y : Pt} (hT : ∀ a b, ContinuousAt (T a b) y)
    (hξ : ∀ a, DifferentiableAt ℝ (fun z => ξ z a) y) (a b : Fin 4) :
    HasDerivAt (fun ε => Einstein1915.Nov11.gpull (fun z => ε • Matrix.of fun μ ν => T μ ν z) (shiftMap ξ ε) y a b)
      (T a b y) 0 := by
  have e : (fun ε => Einstein1915.Nov11.gpull (fun z => ε • Matrix.of fun μ ν => T μ ν z) (shiftMap ξ ε) y a b)
      = fun ε => ∑ ν, (∑ μ, ((if μ = a then 1 else 0) + ε * pd (fun z => ξ z μ) a y)
          * (ε * T μ ν (y + ε • ξ y))) * ((if ν = b then 1 else 0) + ε * pd (fun z => ξ z ν) b y) := by
    funext ε
    simp only [Einstein1915.Nov11.gpull, Matrix.mul_apply, transpose_apply, jac_shift hξ, Matrix.smul_apply,
      of_apply, smul_eq_mul]
    rfl
  rw [e]
  have hJ : ∀ μ c : Fin 4, HasDerivAt (fun ε : ℝ => (if μ = c then 1 else 0) + ε * pd (fun z => ξ z μ) c y)
      (pd (fun z => ξ z μ) c y) 0 := fun μ c => (hasDerivAt_mul_const (pd (fun z => ξ z μ) c y)).const_add _
  have hM : ∀ μ ν : Fin 4, HasDerivAt (fun ε : ℝ => ε * T μ ν (y + ε • ξ y)) (T μ ν y) 0 := fun μ ν => by
    have hc : ContinuousAt (fun ε : ℝ => T μ ν (y + ε • ξ y)) 0 := by
      have hl : ContinuousAt (fun ε : ℝ => y + ε • ξ y) 0 := by fun_prop
      exact ContinuousAt.comp_of_eq (hT μ ν) hl (by simp)
    simpa using hasDerivAt_mul_self hc
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun ν _ =>
    (HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (hJ μ a).mul (hM μ ν)).mul (hJ ν b)
  convert h using 1
  simp

/-- (2a) is the same equation before and after x = x′ + ε ξ(x′) in first order: its left side by `Eq5` (ii), its
right side and source by `src_shift`. -/
theorem eq2a_gauge {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {ξ : Pt → Pt} {y : Pt}
    (hγ : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y) (hξ : ∀ a, ContDiffAt ℝ 3 (fun z => ξ z a) y)
    (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4) :
    lhs2a (gshift γ ξ) μ ν y = rhs2a κ T μ ν y ↔ lhs2a γ μ ν y = rhs2a κ T μ ν y := by
  rw [eq5.2.1 γ ξ y hγ hξ μ ν]

/-! ## (2) exactly: the field equations (2a) of 25 November 1915 -/

/-- (2) as an exact equation: under the hypotheses of (12)–(13) of 4 November, (2) holds at x for all μ, ν exactly
when (2a) of 25 November does (G_im = −κ(T_im − ½ g_im T), leg 4's `scal`, the same scalar as `scalarT`), and, for
κ ≠ 0, exactly when T_μν at x is the T_im that (2a) assigns (leg 4's `T2a`). -/
theorem eq2_exact (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hdet : ∀ y ∈ U, (g y).det ≠ 0) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) (hx : x ∈ U) :
    ((∀ μ ν, lhs2 g μ ν x = rhs2 g κ T μ ν x)
      ↔ ∀ i m, ricci g i m x = -κ * (T i m x - 1 / 2 * g x i m * Einstein1915.Nov25.scal g T x))
    ∧ (κ ≠ 0 → ((∀ μ ν, lhs2 g μ ν x = rhs2 g κ T μ ν x) ↔ ∀ i m, T i m x = Einstein1915.Nov25.T2a g κ i m x)) := by
  have hL : ∀ μ ν, lhs2 g μ ν x = ricci g μ ν x := fun μ ν => eq2.2 U g hU hC2 hs hdet x hx μ ν
  have h1 : (∀ μ ν, lhs2 g μ ν x = rhs2 g κ T μ ν x)
      ↔ ∀ i m, ricci g i m x = -κ * (T i m x - 1 / 2 * g x i m * Einstein1915.Nov25.scal g T x) := by
    simp only [hL]; rfl
  refine ⟨h1, fun hκ => h1.trans ⟨fun h => Einstein1915.Nov25.eq2a_T U g hU hs hdet κ hκ x hx |>.2 T h,
    fun h => ?_⟩⟩
  have hsc : Einstein1915.Nov25.scal g T x = Einstein1915.Nov25.scal g (Einstein1915.Nov25.T2a g κ) x := by
    simp only [Einstein1915.Nov25.scal, h]
  intro i m
  rw [h i m, hsc]
  exact (Einstein1915.Nov25.eq2a_T U g hU hs hdet κ hκ x hx).1 i m

/-! ## (2) as R_μν + S_μν needs the symmetry near the point -/

/-- g = 1 + x₁ E₁₂ (the single off-diagonal entry g_12 = x₁): symmetric where x₁ = 0, so at the origin but on no
neighbourhood of it. -/
noncomputable def gNS : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => 1 + Matrix.of fun a b => if a = 0 ∧ b = 1 then z 0 else 0

theorem pd_gNS (a b c : Fin 4) (x : Pt) :
    pd (fun y => gNS y a b) c x = if a = 0 ∧ b = 1 ∧ c = 0 then 1 else 0 := by
  by_cases h : a = 0 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h
    have e : (fun y => gNS y 0 1) = fun y : Pt => y 0 := by funext y; simp [gNS]
    rw [e, pd_coord']; by_cases hc : c = 0 <;> simp [hc, eq_comm]
  · have e : (fun y => gNS y a b) = fun _ : Pt => (if a = b then 1 else 0 : ℝ) := by
      funext y; simp [gNS, Matrix.one_apply, h]
    rw [e, pd_const, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]

theorem chr_gNS0 (μ ν σ : Fin 4) : chr gNS μ ν σ 0 = br gNS μ ν σ 0 := by
  have e : gNS 0 = 1 := by ext a b; simp [gNS]
  simp [chr, e, Matrix.one_apply]

/-- The field `gNS` is symmetric at the origin, and there the left side of (2) at μ = ν = 1 is not R_11 + S_11: the
quadratic terms differ by −½ (the derivative terms are the same expressions). `Eq2` (i) needs the symmetry near the
point. -/
theorem eq2_needs_symm_near :
    (∀ a b, gNS 0 a b = gNS 0 b a) ∧ lhs2 gNS 0 0 0 - (R13a gNS 0 0 0 + S13b gNS 0 0 0) = -1 / 2 := by
  refine ⟨fun a b => by fin_cases a <;> fin_cases b <;> simp [gNS], ?_⟩
  simp only [lhs2, R13a, S13b, chr_gNS0, br, pd_gNS, Fin.sum_univ_four]
  norm_num
  ring

/-! ## (6) needs (5) near the point -/

/-- (5) holds for `hSq` at the origin, and there (4)'s left side is not (6)'s: (5) at the point alone is not
enough for `Eq6`. -/
theorem eq6_needs_near : (∀ μ, div5 hSq μ 0 = 0) ∧ lhs4 hSq 0 0 0 ≠ box6 hSq 0 0 0 := by
  refine ⟨fun μ => ?_, ?_⟩
  · by_cases hμ : μ = 0
    · subst hμ; rw [div5_hSq]; simp
    · have e : ∀ α : Fin 4, (fun z => hSq z μ α) = fun _ : Pt => (0 : ℝ) := fun α => by
        funext z; simp [hSq, hμ]
      simp [div5, e, pd_const]
  · rw [(eq6.2 0).1, (eq6.2 0).2]; norm_num

/-! ## `Eq7` (i): ∂/∂x₄ = 0 everywhere is weaker than independence of x₄ -/

/-- 1 on the hyperplane x₄ = 0, 0 elsewhere. -/
noncomputable def fJump : Pt → ℝ := fun z => if z 3 = 0 then 1 else 0

theorem fJump_not_cont (z : Pt) (hz : z 3 = 0) : ¬ ContinuousAt fJump z := by
  intro h
  have hl : ContinuousAt (fun t : ℝ => z + t • (Pi.single 3 1 : Pt)) 0 := by fun_prop
  have hc : ContinuousAt (fun t : ℝ => fJump (z + t • (Pi.single 3 1 : Pt))) 0 :=
    ContinuousAt.comp_of_eq h hl (by simp)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hc (1 / 2) (by norm_num)
  have h1 := hd (x := δ / 2) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  have hne : δ / 2 ≠ 0 := by positivity
  simp [fJump, hz, hne] at h1
  norm_num at h1

/-- `fJump` has ∂/∂x₄ = 0 at every point (Lean's `pd`, 0 where not differentiable) and depends on x₄: it satisfies
the hypothesis of `Eq7` (i), which the docstring calls "without x₄-dependence". -/
theorem fJump_pd3 : (∀ z, pd fJump 3 z = 0) ∧ fJump 0 ≠ fJump (Pi.single 3 1) := by
  refine ⟨fun z => ?_, by simp [fJump]⟩
  by_cases hz : z 3 = 0
  · have hnd : ¬ DifferentiableAt ℝ fJump z := fun hd => fJump_not_cont z hz hd.continuousAt
    simp [pd, fderiv_zero_of_not_differentiableAt hnd]
  · have hev : fJump =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      have ho : IsOpen {w : Pt | w 3 ≠ 0} := isOpen_ne_fun (continuous_apply 3) continuous_const
      exact Filter.eventually_of_mem (ho.mem_nhds hz) fun w hw => ite_eq_right hw
    rw [pd_eq_of_eventuallyEq hev, pd_const]

/-! ## (1) over ℂ, as the print has it with x₄ = it -/

/-- The algebra of `Eq1` (ii), (iii) over ℂ: a complex Λ keeps −1 exactly when ΛᵀΛ = 1, and then carries −1 + ε γ
into −1 + ε ΛᵀγΛ. -/
theorem eq1_complex (Λ γ0 : Matrix (Fin 4) (Fin 4) ℂ) (ε : ℂ) :
    (Λᵀ * (-1) * Λ = -1 ↔ Λᵀ * Λ = 1)
    ∧ (Λᵀ * Λ = 1 → Λᵀ * (-1 + ε • γ0) * Λ = -1 + ε • (Λᵀ * γ0 * Λ)) := by
  refine ⟨⟨fun h => ?_, fun h => by simp [h]⟩, fun h => ?_⟩
  · have := congrArg Neg.neg h; simpa [Matrix.mul_neg] using this
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, h, Matrix.mul_smul,
      Matrix.smul_mul]

/-! ## The left side of (4) is divergence-free: (4) forces the source to be conserved -/

/-- The linearized contracted Bianchi identity: for h with each component C³ at y, Σ_ν ∂/∂x_ν of the left side of
(4) is 0 for every μ (third derivatives exchanged by Schwarz). -/
theorem div_lhs4 {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 3 (fun z => h z a b) y)
    (μ : Fin 4) : ∑ ν, pd (fun z => lhs4 h μ ν z) ν y = 0 := by
  have hd : ∀ a b c d, DifferentiableAt ℝ (pd2 (fun z => h z a b) c d) y := fun a b c d =>
    differentiableAt_pd (contDiffAt_pd2' (hC a b) c) d
  have hS : ∀ F : Fin 4 → Pt → ℝ, (∀ i, DifferentiableAt ℝ (F i) y) →
      DifferentiableAt ℝ (fun z => ∑ i, F i z) y := fun F hF => DifferentiableAt.fun_sum fun i _ => hF i
  have hT12 : ∀ a b c d e, pd (pd2 (fun z => h z a b) c d) e y = pd (pd2 (fun z => h z a b) d c) e y :=
    fun a b c d e => pd3_s12 (hC a b) c d e
  have hT23 : ∀ a b c d e, pd (pd2 (fun z => h z a b) c d) e y = pd (pd2 (fun z => h z a b) c e) d y :=
    fun a b c d e => pd3_s23 (hC a b) c d e
  have hpd : ∀ ν, pd (fun z => lhs4 h μ ν z) ν y =
      ∑ α, pd (pd2 (fun z => h z μ ν) α α) ν y - ∑ α, pd (pd2 (fun z => h z μ α) ν α) ν y
      - ∑ α, pd (pd2 (fun z => h z ν α) μ α) ν y
      + delta μ ν * ∑ α, ∑ β, pd (pd2 (fun z => h z α β) α β) ν y := by
    intro ν
    have hA : DifferentiableAt ℝ (fun z => ∑ α, pd2 (fun w => h w μ ν) α α z) y := hS _ fun α => hd μ ν α α
    have hB : DifferentiableAt ℝ (fun z => ∑ α, pd2 (fun w => h w μ α) ν α z) y := hS _ fun α => hd μ α ν α
    have hC' : DifferentiableAt ℝ (fun z => ∑ α, pd2 (fun w => h w ν α) μ α z) y := hS _ fun α => hd ν α μ α
    have hDi : ∀ α, DifferentiableAt ℝ (fun z => ∑ β, pd2 (fun w => h w α β) α β z) y :=
      fun α => hS _ fun β => hd α β α β
    have hD : DifferentiableAt ℝ (fun z => ∑ α, ∑ β, pd2 (fun w => h w α β) α β z) y := hS _ hDi
    have hAB : DifferentiableAt ℝ (fun z => ∑ α, pd2 (fun w => h w μ ν) α α z
        - ∑ α, pd2 (fun w => h w μ α) ν α z) y := hA.sub hB
    have hABC : DifferentiableAt ℝ (fun z => ∑ α, pd2 (fun w => h w μ ν) α α z
        - ∑ α, pd2 (fun w => h w μ α) ν α z - ∑ α, pd2 (fun w => h w ν α) μ α z) y := hAB.sub hC'
    have hDc : DifferentiableAt ℝ (fun z => delta μ ν * ∑ α, ∑ β, pd2 (fun w => h w α β) α β z) y :=
      hD.const_mul _
    show pd (fun z => ∑ α, pd2 (fun w => h w μ ν) α α z - ∑ α, pd2 (fun w => h w μ α) ν α z
        - ∑ α, pd2 (fun w => h w ν α) μ α z + delta μ ν * ∑ α, ∑ β, pd2 (fun w => h w α β) α β z) ν y = _
    rw [pd_add hABC hDc, pd_sub hAB hC', pd_sub hA hB, pd_const_mul hD, pd_sum (fun α => hd μ ν α α),
      pd_sum (fun α => hd μ α ν α), pd_sum (fun α => hd ν α μ α), pd_sum hDi]
    simp only [pd_sum (fun β => hd _ β _ β)]
  simp only [hpd, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 : ∑ ν, ∑ α, pd (pd2 (fun z => h z μ α) ν α) ν y = ∑ ν, ∑ α, pd (pd2 (fun z => h z μ ν) α α) ν y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hT23 μ a b a b
  have h4 : ∑ ν, delta μ ν * ∑ α, ∑ β, pd (pd2 (fun z => h z α β) α β) ν y
      = ∑ α, ∑ β, pd (pd2 (fun z => h z α β) α β) μ y := by
    simp [delta, Finset.sum_ite_eq]
  have h3 : ∑ ν, ∑ α, pd (pd2 (fun z => h z ν α) μ α) ν y = ∑ α, ∑ β, pd (pd2 (fun z => h z α β) α β) μ y :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hT12, hT23, hT12]
  rw [h2, h4, h3]
  ring

/-- (4) on a neighbourhood of y forces Σ_ν ∂T_μν/∂x_ν = 0 at y for κ ≠ 0 (γ′ with C³ components, T differentiable
at y): the source of (4), and so of (6), cannot be prescribed freely. -/
theorem eq4_conserves {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 3 (fun z => h z a b) y)
    {κ : ℝ} (hκ : κ ≠ 0) {T : Fin 4 → Fin 4 → Pt → ℝ} (hT : ∀ a b, DifferentiableAt ℝ (T a b) y)
    (h4 : ∀ᶠ z in 𝓝 y, ∀ μ ν, lhs4 h μ ν z = 2 * κ * T μ ν z) (μ : Fin 4) : ∑ ν, pd (T μ ν) ν y = 0 := by
  have e : ∀ ν, pd (fun z => lhs4 h μ ν z) ν y = 2 * κ * pd (T μ ν) ν y := fun ν => by
    rw [pd_eq_of_eventuallyEq (h4.mono fun z hz => hz μ ν) ν, pd_const_mul (hT μ ν)]
  have h0 := div_lhs4 hC μ
  simp only [e, ← Finset.mul_sum] at h0
  exact (mul_eq_zero.1 h0).resolve_left (by positivity)

/-! ## "vier willkürlich vorgeschriebenen Beziehungen": not every four -/

/-- No substitution with det J ≠ 0 at y gives g′_1a = 0 for a = 1, …, 4 where det g ≠ 0: the four relations
g′_11 = g′_12 = g′_13 = g′_14 = 0 cannot be prescribed (det g′ = (det J)² det g ≠ 0). -/
theorem four_relations_not_free (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → Pt) (y : Pt)
    (hg : (g (φ y)).det ≠ 0) (hJ : (Einstein1915.Nov11.jac φ y).det ≠ 0) :
    ¬ ∀ a, Einstein1915.Nov11.gpull g φ y 0 a = 0 := by
  intro h
  have h0 := Matrix.det_eq_zero_of_row_eq_zero 0 h
  simp only [Einstein1915.Nov11.gpull, Matrix.det_mul, Matrix.det_transpose] at h0
  exact mul_ne_zero (mul_ne_zero hJ hg) hJ h0

end Einstein1918.Gravitationswellen
