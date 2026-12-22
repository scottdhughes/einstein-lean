import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Naeherung1916.Statements45
import EinsteinFormal.Gravitationswellen1918.Proofs40
import EinsteinFormal.Gravitationswellen1918.Proofs44

/-!
# Proofs for *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), introduction and § 1, leg 45

The thirteen Props of `Statements45.lean`. The paper's equations are those of § 1 and § 2 of *Über Gravitationswellen*
(1918), and most steps are lemmas of legs 39–40 (`EinsteinFormal.Gravitationswellen1918.Proofs40`), named in full where
the names would clash.

* (3), (4), (5): ∂² of γ′ + ψδ and of its trace at a point (`pd2_sub3`, `pd2_trsub3`), the two divergence sums 0 where
  (4) holds near y (`sum_pd2_div0`); `eq3_i`, `eq3_iii`, `eq3`.
* (6), (7), (8), (9): the first row of p. 690 as Σ ∂²γ′ − ½ δ Σ_β Σ ∂²γ′_ββ (`row690_eq`), its trace gives the
  equivalence with (6); `eq6`; Σ_ν ∂/∂x_ν of (6) through leg 39's left side of (4) and its divergence (`eq6_lhs`,
  `div_lhs4`); `eq7`; (8), (8a) by leg 39's (3) (`sub3_half`); `eq8`; (9) is leg 39's (7) of 1918 (`eq9`).
* (1) of p. 688 and the sentence of p. 692: leg 39's (1) and its law under x = Λx′; γ′ of (8a) under ΛᵀΛ = 1 through
  the trace (`prime3_orth`); the control ξ = (x₁²/4, 0, 0, 0) by leg 39's `eq5_zero`, `eq5_i` (`xiX_diff`); `eq1`.
* (1) and (2) of p. 689: Jacobi's formula for g > 0, ∂ log√g/∂x_α = Σ_ρ {αρ, ρ} near x (`pdlog_chr_pos`; leg 28's
  `pdlog_chr` is the case g < 0), so R_μν and S_μν of (1) are (13a) and (13b) of 4 November 1915 (`R1N_eq`,
  `S1N_eq`, `differentiableAt_chr`); along `gamFam` the determinant is positive near ε = 0 (`det_gamFam_pos`), and
  R + S is leg 39's `lhs2` there (`gamFam_symm`, `gamFam_cd2`, `RS_gamFam_ev`); the two sides of (2) are minus those
  of (2a) of 1918 (`lhs2N_eq`, `rhs2N_eq`), so leg 39's `eq2a` gives the first-order parts; S_μν along the family is
  ε times a continuous function of ε (`S13b_gamFam`, `hasDerivAt_S13b`); `eqField689`.
* The bracket of p. 690 and the −4ϰ row: t of (11) is the bracket over 4ϰ (`t9err_brk`, by definition); the
  divergence of the bracket is the left side of (6) multiplied by ∂γ′ (`div_brk690`, leg 40's `eqFn_iii` at ϰ = ½
  with T the left side of (6)); with ∂γ for ∂γ′ the difference is through ∂γ_μν/∂x_σ = ∂γ′_μν/∂x_σ
  − ½ δ_μν ∂(Σγ′)/∂x_σ (leg 40's `pd_prime3`); `eqEnergy690`.
* (10), (11): t of (11) and of (9) of 1918 differentiable where γ′ is C² (`diff_t9err`, `diff_t9`); Σ ∂(T + t)/∂x_ν
  by leg 40's `eqFn_i`, `eqFn_iii` and `eq8_i` (`eq10_ii`); the witness γ′_11 = ϰx₂², γ′_22 = ϰx₁² (`hN45_fun`,
  `cd2_hN45`, `pd_hN45`, `pd2_hN45`); `eq10`.
* (7a): the lowest-order part of √g Σ g^σα εT_αμ by the product with ε (Grundlage's `hasDerivAt_of_eq_mul`, leg 40's
  `det_gamFam_zero`, `inv_gamFam0`); ∂g^ϱσ/∂x_μ by leg 40's `eqEnergy157` (ii); ∂g_ϱσ/∂x_μ = ε ∂γ_ϱσ/∂x_μ
  (`pd_gamFam`); `eq7a`.
* (12), (13), (14): leg 40's `eq10` and `uC`; `eq12`; leg 40's `eq11` for the sphere, and at −ρ₀ for the closed form
  with T_44 = +ρ₀; `eq13`; leg 40's `eq11a` (ii), −1 + γ of (8) for γ′_44 = A/r is `deSitter (A/2r)`, compared entry by
  entry with `printed14`; `eq14`.* Further lemmas: the exact momentum-energy law of p. 691 is minus the left side of
  (7a) with −√g T_μ^σ under the derivative and √g T^ϱσ in the second term, exactly (`exact_law_lhs7a`, by 4 November
  1915's `pd_inv`); with the covariant T and the factorwise replacement it differs from (7a) in the second order, for
  γ₁₁ = x₁, T₁₁ = 1 by ε² Σ_σ ∂Q_σ1/∂x_σ = −ε²/2 (`hR45`, `TR45`, `gamFam_hR45`, `det_gR`, `inv_gR`, `hasDerivAt_sqrtR`,
  `hasDerivAt_invR`, `exact_law_gap`); the witness of `Eq10` (iii) satisfies (10) with t of (9) of 1918
  (`witness_t9_conserved`); |g_μν| of the printed (14) is (1 + a)⁴, of (11a) of 1918 (1 + a)³(1 − a) (`det_printed14`,
  `det_deSitter`); (4) at a point does not give `Eq3` (ii) (`hG45`, `hG45_fun`, `eq3_ii_needs_nhds`), and ϰ = 0 defeats
  `Eq7` (ii) (`TK45`, `eq7_ii_needs_kappa`).
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt pd pd2 br chr R13a S13b pd_eq_of_eventuallyEq pd_add pd_sub pd_neg pd_sum pd_const
  pd_const_mul pd_log pd2_comm differentiableAt_pd differentiableAt_det differentiableAt_br)
open Einstein1915.Nov18 (rr)
open Einstein1916.Grundlage (delta lap3 ballPot ballMass gup gup_apply inv_symm pd_cmul pd2_cmul pd2_zero
  pd_sq_coord hasDerivAt_of_eq_mul contAt_sum differentiableAt_inv4)
open Einstein1918.Gravitationswellen (gamFam gamFam_apply linMap shiftMap xiX gshift lhs2 rhs2 lhs2a rhs2a prime3
  lhs4 div5 box6 trp t9 t9err gp11 gp11_apply T10rest pm deSitter uC rhs8 brk157 CF chr_gamFam contAt_CF
  contAt_pdCF pd_CF0 pd_br pd_gamFam inv_gamFam0 det_gamFam_zero hasDerivAt_det_gamFam contAt_inv_gamFam
  lhs2_eq_RS chr_symm_of_ev ev_cd2 pd2_sub_at pd2_congr cd2_trp pd_trp pd2_trp pd_prime3 eq5_zero eq5_i pd_xiX
  eq6_lhs div_lhs4 eq8_i eqFn_i eqFn_iii t9err_fun brk157_fun diff_sP1 diff_sP2 diff_sP3 diff_sP4 pd2_sqi)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Naeherung

/-! ## Second derivatives at a point, and (3) -/

theorem pd2_add_at {f h : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (c d : Fin 4) :
    pd2 (fun z => f z + h z) c d y = pd2 f c d y + pd2 h c d y := by
  have hev : pd (fun z => f z + h z) c =ᶠ[𝓝 y] fun z => pd f c z + pd h c z := by
    filter_upwards [ev_cd2 hf, ev_cd2 hh] with z hfz hhz
    exact pd_add (hfz.differentiableAt (by simp)) (hhz.differentiableAt (by simp)) c
  show pd (pd (fun z => f z + h z) c) d y = pd (pd f c) d y + pd (pd h c) d y
  rw [pd_eq_of_eventuallyEq hev d, pd_add (differentiableAt_pd hf c) (differentiableAt_pd hh c)]

theorem sum_delta_left (μ : Fin 4) (f : Fin 4 → ℝ) : ∑ α, delta μ α * f α = f μ := by
  simp [delta, Matrix.of_apply]

theorem sub3_apply (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ψ : Pt → ℝ) (z : Pt) (a b : Fin 4) :
    sub3 γ' ψ z a b = γ' z a b + delta a b * ψ z := by
  simp only [sub3, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, delta, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

/-- (8): γ of (3) with ψ of (5) is γ′ of (3) of 1918 (`prime3`). -/
theorem sub3_half (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) : sub3 γ' (fun z => -(1 / 2) * trp γ' z) = prime3 γ' := by
  funext z; ext a b
  rw [sub3_apply]
  simp only [prime3, trp, Matrix.of_apply]
  ring

section Field3

variable {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {ψ : Pt → ℝ} {y : Pt}

theorem pd2_sub3 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (hψ : ContDiffAt ℝ 2 ψ y) (a b c d : Fin 4) :
    pd2 (fun z => sub3 γ' ψ z a b) c d y = pd2 (fun z => γ' z a b) c d y + delta a b * pd2 ψ c d y := by
  have e : (fun z => sub3 γ' ψ z a b) = fun z => γ' z a b + delta a b * ψ z :=
    funext fun z => sub3_apply γ' ψ z a b
  rw [e, pd2_add_at (hC a b) (contDiffAt_const.mul hψ), pd2_cmul]

theorem pd2_trsub3 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (hψ : ContDiffAt ℝ 2 ψ y) (c d : Fin 4) :
    pd2 (fun z => ∑ α, sub3 γ' ψ z α α) c d y = pd2 (trp γ') c d y + 4 * pd2 ψ c d y := by
  have e : (fun z => ∑ α, sub3 γ' ψ z α α) = fun z => trp γ' z + 4 * ψ z := by
    funext z
    simp only [sub3_apply, trp, Finset.sum_add_distrib, delta, Matrix.of_apply, ite_true, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [e, pd2_add_at (cd2_trp hC) (contDiffAt_const.mul hψ), pd2_cmul]

/-- With (4) near y, Σ_α ∂²γ′_mα/∂x_n∂x_α = ∂/∂x_n Σ_α ∂γ′_mα/∂x_α = 0 (as in leg 39's `eq6_lhs`). -/
theorem sum_pd2_div0 (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y)
    (h4 : ∀ᶠ z in 𝓝 y, ∀ μ, div5 γ' μ z = 0) (m n : Fin 4) :
    ∑ α, pd2 (fun z => γ' z m α) n α y = 0 := by
  have e1 : ∑ α, pd2 (fun z => γ' z m α) n α y = pd (fun z => ∑ α, pd (fun w => γ' w m α) α z) n y := by
    rw [pd_sum fun α => differentiableAt_pd (hC m α) α]
    exact sum_congr rfl fun α _ => pd2_comm (hC m α) n α
  have e2 : (fun z => ∑ α, pd (fun w => γ' w m α) α z) =ᶠ[𝓝 y] fun _ => 0 := h4.mono fun z hz => hz m
  rw [e1, pd_eq_of_eventuallyEq e2, pd_const]

theorem eq3_i (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (hψ : ContDiffAt ℝ 2 ψ y) (μ ν : Fin 4) :
    lhs2N (sub3 γ' ψ) μ ν y
      = ∑ α, pd2 (fun z => γ' z μ α) ν α y + ∑ α, pd2 (fun z => γ' z ν α) μ α y + row689 γ' ψ μ ν y := by
  simp only [lhs2N, pd2_sub3 hC hψ, pd2_trsub3 hC hψ]
  have h1 : ∑ α, (pd2 (fun z => γ' z μ α) ν α y + delta μ α * pd2 ψ ν α y)
      = ∑ α, pd2 (fun z => γ' z μ α) ν α y + pd2 ψ ν μ y := by
    rw [sum_add_distrib, sum_delta_left μ (fun α => pd2 ψ ν α y)]
  have h2 : ∑ α, (pd2 (fun z => γ' z ν α) μ α y + delta ν α * pd2 ψ μ α y)
      = ∑ α, pd2 (fun z => γ' z ν α) μ α y + pd2 ψ μ ν y := by
    rw [sum_add_distrib, sum_delta_left ν (fun α => pd2 ψ μ α y)]
  have h3 : ∑ α, (pd2 (fun z => γ' z μ ν) α α y + delta μ ν * pd2 ψ α α y)
      = box6 γ' μ ν y + delta μ ν * ∑ α, pd2 ψ α α y := by
    rw [sum_add_distrib, ← mul_sum]; rfl
  rw [h1, h2, h3, pd2_comm hψ ν μ]
  simp only [row689]
  ring

theorem eq3_iii (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) (hψ : ContDiffAt ℝ 2 ψ y) (μ ν : Fin 4) :
    -pd2 (trp γ') μ ν y + 2 * pd2 ψ μ ν y - 4 * pd2 ψ μ ν y = -pd2 (fun z => trp γ' z + 2 * ψ z) μ ν y := by
  rw [pd2_add_at (cd2_trp hC) (contDiffAt_const.mul hψ), pd2_cmul]
  ring

end Field3

theorem eq3 : Eq3 := by
  intro γ' ψ y hC hψ
  refine ⟨eq3_i hC hψ, fun h4 μ ν => ?_, eq3_iii hC hψ, fun h5 μ ν => ?_⟩
  · rw [eq3_i hC hψ, sum_pd2_div0 hC h4, sum_pd2_div0 hC h4]; ring
  · have h0 : pd2 (fun z => trp γ' z + 2 * ψ z) μ ν y = 0 := by
      rw [pd2_congr (h5.mono fun z hz => hz) μ ν, pd2_zero]
    have h := eq3_iii hC hψ μ ν
    rw [h0] at h
    simp only [row689]
    linarith

/-! ## (6), (7), (8) -/

theorem row690_eq {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y)
    (μ ν : Fin 4) : row690 γ' μ ν y = box6 γ' μ ν y - 1 / 2 * delta μ ν * ∑ β, box6 γ' β β y := by
  have hS : ∑ α, pd2 (trp γ') α α y = ∑ β, box6 γ' β β y := by
    simp only [pd2_trp hC, box6]; exact Finset.sum_comm
  have e : ∀ α, pd2 (fun z => γ' z μ ν - 1 / 2 * delta μ ν * trp γ' z) α α y
      = pd2 (fun z => γ' z μ ν) α α y - 1 / 2 * delta μ ν * pd2 (trp γ') α α y := fun α => by
    rw [pd2_sub_at (hC μ ν) (contDiffAt_const.mul (cd2_trp hC)), pd2_cmul]
  simp only [row690, e, sum_sub_distrib, ← mul_sum, hS]
  rfl

theorem eq6 : Eq6 := by
  intro γ' y hC
  have hψ : ContDiffAt ℝ 2 (fun z => -(1 / 2) * trp γ' z) y := contDiffAt_const.mul (cd2_trp hC)
  have hi : ∀ μ ν : Fin 4, row689 γ' (fun z => -(1 / 2) * trp γ' z) μ ν y = -row690 γ' μ ν y := by
    intro μ ν
    have hS : ∑ α, pd2 (trp γ') α α y = ∑ β, box6 γ' β β y := by
      simp only [pd2_trp hC, box6]; exact Finset.sum_comm
    simp only [row689, pd2_cmul, row690_eq hC, ← mul_sum, hS]
    ring
  have hii : ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
      (∀ μ ν, row690 γ' μ ν y = rhs2a κ T μ ν y) ↔ (∀ μ ν, box6 γ' μ ν y = 2 * κ * T μ ν y) := by
    intro κ T
    constructor
    · intro h μ ν
      have htr : ∑ β, box6 γ' β β y = 2 * κ * ∑ β, T β β y := by
        have hs := fun μ => h μ μ
        simp only [row690_eq hC, rhs2a, delta, Matrix.of_apply, ite_true] at hs
        simp only [Fin.sum_univ_four] at hs ⊢
        linarith [hs 0, hs 1, hs 2, hs 3]
      have := h μ ν
      rw [row690_eq hC, htr] at this
      simp only [rhs2a] at this
      linear_combination this
    · intro h μ ν
      have htr : ∑ β, box6 γ' β β y = 2 * κ * ∑ β, T β β y := by
        rw [mul_sum]; exact sum_congr rfl fun β _ => h β β
      rw [row690_eq hC, htr, h μ ν]
      simp only [rhs2a]; ring
  refine ⟨hi, hii, fun h4 κ T => ?_⟩
  have hL : ∀ μ ν, lhs2N (prime3 γ') μ ν y = -row690 γ' μ ν y := fun μ ν => by
    rw [← sub3_half, (eq3 γ' _ y hC hψ).2.1 h4 μ ν, hi]
  have hR : ∀ μ ν, rhs2N κ T μ ν y = -rhs2a κ T μ ν y := fun μ ν => by simp only [rhs2N, rhs2a]; ring
  rw [← hii κ T]
  constructor
  · intro h μ ν; have := h μ ν; rw [hL, hR] at this; linarith
  · intro h μ ν; rw [hL, hR, h μ ν]

theorem eq7 : Eq7 := by
  intro γ' y hC h4
  have hC2 : ∀ᶠ z in 𝓝 y, ∀ a b, ContDiffAt ℝ 2 (fun w => γ' w a b) z :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      ((hC a b).eventually (by simp)).mono fun z hz => hz.of_le (by norm_num)
  have hi : ∀ μ : Fin 4, ∑ ν, pd (box6 γ' μ ν) ν y = 0 := by
    intro μ
    have hev : ∀ ν, box6 γ' μ ν =ᶠ[𝓝 y] fun z => lhs4 γ' μ ν z := fun ν => by
      filter_upwards [hC2, h4.eventually_nhds] with z hz h4z
      exact (eq6_lhs hz h4z μ ν).symm
    rw [sum_congr rfl fun ν _ => pd_eq_of_eventuallyEq (hev ν) ν]
    exact div_lhs4 hC μ
  refine ⟨hi, fun κ T hκ h6 μ => ?_⟩
  have hT : ∀ ν, T μ ν =ᶠ[𝓝 y] fun z => (2 * κ)⁻¹ * box6 γ' μ ν z := fun ν =>
    h6.mono fun z hz => by
      show T μ ν z = (2 * κ)⁻¹ * box6 γ' μ ν z
      rw [hz μ ν]; field_simp
  rw [sum_congr rfl fun ν _ => by rw [pd_eq_of_eventuallyEq (hT ν), pd_cmul], ← mul_sum, hi μ, mul_zero]

theorem eq8 : Eq8 := fun γ' =>
  ⟨sub3_half γ', fun z => ⟨(Einstein1918.Gravitationswellen.eq3 γ' z).1, (Einstein1918.Gravitationswellen.eq3 γ' z).2⟩⟩

theorem eq9 : Eq9 := Einstein1918.Gravitationswellen.eq7

/-! ## (1) of p. 688 and the sentence of p. 692 -/

theorem prime3_orth (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : Λᵀ * Λ = 1) (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) :
    prime3 (fun z => Λᵀ * γ (Λ *ᵥ z) * Λ) y = Λᵀ * prime3 γ (Λ *ᵥ y) * Λ := by
  have hΛ' : Λ * Λᵀ = 1 := mul_eq_one_comm.mp hΛ
  have hp : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
      (Matrix.of fun μ ν => M μ ν - 1 / 2 * delta μ ν * ∑ α, M α α) = M - (1 / 2 * M.trace) • 1 := by
    intro M; ext μ ν
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, delta, Matrix.trace,
      Matrix.diag, smul_eq_mul]
    split_ifs <;> ring
  have htr : (Λᵀ * γ (Λ *ᵥ y) * Λ).trace = (γ (Λ *ᵥ y)).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hΛ', Matrix.one_mul]
  simp only [prime3]
  rw [hp, hp, htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hΛ]

theorem xiX_diff (y : Pt) (a : Fin 4) : DifferentiableAt ℝ (fun z => xiX z a) y := by
  fin_cases a <;> simp [xiX]
  fun_prop

theorem eq1 : Eq1 := by
  refine ⟨Einstein1918.Gravitationswellen.eq1.1, fun Λ hΛ γ ε y =>
    ⟨Einstein1918.Gravitationswellen.eq1.2.2 Λ hΛ γ ε y, prime3_orth Λ hΛ γ y⟩, ?_, ?_⟩
  · exact eq5_zero (fun _ => 0) xiX ![1, 0, 0, 0] (xiX_diff _)
  · have h := eq5_i (γ := fun _ => 0) (y := ![1, 0, 0, 0]) (fun a b => continuousAt_const) (xiX_diff _) 0 0
    convert h using 1
    simp only [gshift, Matrix.of_apply, pd_xiX]
    norm_num

/-! ## (1) and (2) of p. 689 -/

theorem differentiableAt_chr {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) x) (hd : (g x).det ≠ 0) (μ ν σ : Fin 4) :
    DifferentiableAt ℝ (chr g μ ν σ) x := by
  have hinv := differentiableAt_inv4 (fun i j => (hg i j).differentiableAt (by norm_num)) hd
  show DifferentiableAt ℝ (fun z => ∑ α, (g z)⁻¹ σ α * br g μ ν α z) x
  exact DifferentiableAt.fun_sum fun α _ => (hinv σ α).fun_mul (differentiableAt_br hg μ ν α)

/-- Jacobi's formula for g > 0: ∂ log√g/∂x_α = Σ_ρ {αρ, ρ} near x, where g is C² at x, symmetric near x and of
positive determinant at x (leg 28's `pdlog_chr` is the case g < 0, with √−g). -/
theorem pdlog_chr_pos {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) x) (hs : ∀ᶠ z in 𝓝 x, ∀ a b, g z a b = g z b a)
    (hpos : 0 < (g x).det) :
    ∀ᶠ z in 𝓝 x, ∀ α, pd (fun w => Real.log (Real.sqrt (g w).det)) α z = ∑ ρ, chr g α ρ ρ z := by
  have hcd : ∀ᶠ z in 𝓝 x, ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) z :=
    eventually_all.2 fun μ => eventually_all.2 fun ν => (hg μ ν).eventually (by simp)
  have hdet : ∀ᶠ z in 𝓝 x, 0 < (g z).det :=
    continuousAt_const.eventually_lt
      (differentiableAt_det fun μ ν => (hg μ ν).differentiableAt (by norm_num)).continuousAt hpos
  filter_upwards [hcd, hdet.eventually_nhds, hs] with z hcz hdz hsz
  intro α
  have hgz : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) z := fun μ ν => (hcz μ ν).differentiableAt (by norm_num)
  have hz : 0 < (g z).det := hdz.self_of_nhds
  have hev : (fun w => Real.log (Real.sqrt (g w).det)) =ᶠ[𝓝 z] fun w => 1 / 2 * Real.log (g w).det := by
    filter_upwards [hdz] with w hw
    rw [Real.log_sqrt hw.le]; ring
  rw [pd_eq_of_eventuallyEq hev, pd_cmul, pd_log (differentiableAt_det hgz) hz.ne',
    Einstein1916.Grundlage.pd_det hgz hz.ne' α, ← mul_assoc ((g z).det)⁻¹, inv_mul_cancel₀ hz.ne', one_mul]
  have hinv : ∀ a b, (g z)⁻¹ a b = (g z)⁻¹ b a := inv_symm (g z) hsz
  have hgup : ∀ μ ν, gup (g z) μ ν = (g z)⁻¹ μ ν := fun μ ν => by rw [gup_apply, hinv]
  have h13 : ∑ ρ, ∑ β, (g z)⁻¹ ρ β * pd (fun w => g w α ρ) β z
      = ∑ ρ, ∑ β, (g z)⁻¹ ρ β * pd (fun w => g w α β) ρ z := by
    rw [Finset.sum_comm]; exact sum_congr rfl fun ρ _ => sum_congr rfl fun β _ => by rw [hinv]
  have hexp : ∀ ρ β, (g z)⁻¹ ρ β * br g α ρ β z
      = 1 / 2 * ((g z)⁻¹ ρ β * pd (fun w => g w α β) ρ z) + 1 / 2 * ((g z)⁻¹ ρ β * pd (fun w => g w ρ β) α z)
        - 1 / 2 * ((g z)⁻¹ ρ β * pd (fun w => g w α ρ) β z) := fun ρ β => by simp only [br]; ring
  have hchr : ∑ ρ, chr g α ρ ρ z = ∑ ρ, ∑ β, (g z)⁻¹ ρ β * br g α ρ β z := rfl
  rw [hchr]
  simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, h13, hgup]
  ring

theorem R1N_eq {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hs : ∀ᶠ z in 𝓝 x, ∀ a b, g z a b = g z b a)
    (μ ν : Fin 4) : R1N g μ ν x = R13a g μ ν x := by
  simp only [R1N, R13a]
  arith_congr
  exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by rw [chr_symm_of_ev hs ν β α]

theorem S1N_eq {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ a b, g z a b = g z b a) (hpos : 0 < (g x).det) (μ ν : Fin 4) :
    S1N g μ ν x = S13b g μ ν x := by
  have hkey := pdlog_chr_pos hg hs hpos
  have hC := differentiableAt_chr hg hpos.ne'
  have hL1 : ∀ α, pd (fun w => Real.log (Real.sqrt (g w).det)) α x = ∑ ρ, chr g α ρ ρ x := hkey.self_of_nhds
  have hL2 : pd2 (fun w => Real.log (Real.sqrt (g w).det)) μ ν x = ∑ ρ, pd (chr g μ ρ ρ) ν x := by
    show pd (pd (fun w => Real.log (Real.sqrt (g w).det)) μ) ν x = _
    rw [pd_eq_of_eventuallyEq (hkey.mono fun z hz => hz μ) ν, pd_sum (F := fun ρ => chr g μ ρ ρ) fun ρ => hC μ ρ ρ]
  have h2 : ∑ α, chr g μ ν α x * pd (fun w => Real.log (Real.sqrt (g w).det)) α x
      = ∑ l, ∑ ρ, chr g μ ν ρ x * chr g ρ l l x := by
    simp only [hL1, mul_sum]
    exact Finset.sum_comm
  show pd2 (fun w => Real.log (Real.sqrt (g w).det)) μ ν x
      - ∑ α, chr g μ ν α x * pd (fun w => Real.log (Real.sqrt (g w).det)) α x
    = ∑ l, pd (chr g μ l l) ν x - ∑ l, ∑ ρ, chr g μ ν ρ x * chr g ρ l l x
  rw [hL2, h2]

theorem gamFam_symm {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hs : ∀ᶠ z in 𝓝 y, ∀ a b, γ z a b = γ z b a)
    (ε : ℝ) : ∀ᶠ z in 𝓝 y, ∀ a b, gamFam γ ε z a b = gamFam γ ε z b a :=
  hs.mono fun z hz a b => by
    rw [gamFam_apply, gamFam_apply, hz a b]
    by_cases h : a = b
    · rw [h]
    · simp [h, Ne.symm h]

theorem gamFam_cd2 {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (ε : ℝ) (a b : Fin 4) : ContDiffAt ℝ 2 (fun z => gamFam γ ε z a b) y := by
  simp only [gamFam_apply]
  exact contDiffAt_const.add (contDiffAt_const.mul (hC a b))

theorem det_gamFam_pos (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (gamFam γ ε y).det := by
  have h0 : (0 : ℝ) < (gamFam γ 0 y).det := by rw [det_gamFam_zero]; norm_num
  exact continuousAt_const.eventually_lt (hasDerivAt_det_gamFam γ y).continuousAt h0

theorem RS_gamFam_ev {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (hs : ∀ᶠ z in 𝓝 y, ∀ a b, γ z a b = γ z b a) (μ ν : Fin 4) :
    (fun ε => R1N (gamFam γ ε) μ ν y + S1N (gamFam γ ε) μ ν y) =ᶠ[𝓝 0] fun ε => lhs2 (gamFam γ ε) μ ν y := by
  filter_upwards [det_gamFam_pos γ y] with ε hε
  rw [R1N_eq (gamFam_symm hs ε), S1N_eq (gamFam_cd2 hC ε) (gamFam_symm hs ε) hε, lhs2_eq_RS (gamFam_symm hs ε)]

theorem lhs2N_eq {γ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (μ ν : Fin 4) : lhs2N γ μ ν y = -lhs2a γ μ ν y := by
  have ht : pd2 (fun z => ∑ α, γ z α α) μ ν y = ∑ α, pd2 (fun z => γ z α α) μ ν y := pd2_trp hC μ ν
  simp only [lhs2N, lhs2a, ht, sum_add_distrib, sum_sub_distrib]
  ring

theorem rhs2N_eq (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4) (y : Pt) : rhs2N κ T μ ν y = -rhs2a κ T μ ν y := by
  simp only [rhs2N, rhs2a]; ring

theorem S13b_gamFam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) (ε : ℝ) :
    S13b (gamFam γ ε) μ ν y = ε * (∑ l, pd (fun z => CF γ μ l l z ε) ν y
      - ε * ∑ l, ∑ ρ, CF γ μ ν ρ y ε * CF γ ρ l l y ε) := by
  have hp : ∀ a b c d, pd (chr (gamFam γ ε) a b c) d y = ε * pd (fun z => CF γ a b c z ε) d y := by
    intro a b c d
    have e : chr (gamFam γ ε) a b c = fun z => ε * CF γ a b c z ε := funext fun z => chr_gamFam γ ε a b c z
    rw [e, pd_cmul]
  simp only [S13b, hp, chr_gamFam, Fin.sum_univ_four]
  ring

theorem hasDerivAt_S13b (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y)
    (μ ν : Fin 4) : HasDerivAt (fun ε => S13b (gamFam γ ε) μ ν y)
      (-(1 / 2) * pd2 (fun z => ∑ α, γ z α α) μ ν y) 0 := by
  have hc : ContinuousAt (fun ε => ∑ l, pd (fun z => CF γ μ l l z ε) ν y
      - ε * ∑ l, ∑ ρ, CF γ μ ν ρ y ε * CF γ ρ l l y ε) 0 := by
    have hq : ∀ l ρ, ContinuousAt (fun ε => CF γ μ ν ρ y ε * CF γ ρ l l y ε) 0 := fun l ρ =>
      (contAt_CF γ μ ν ρ y).fun_mul (contAt_CF γ ρ l l y)
    have h1 : ContinuousAt (fun ε => ∑ l, pd (fun z => CF γ μ l l z ε) ν y) 0 :=
      contAt_sum _ fun l => contAt_pdCF γ y hC μ l l ν
    have h2 : ContinuousAt (fun ε => ∑ l, ∑ ρ, CF γ μ ν ρ y ε * CF γ ρ l l y ε) 0 :=
      contAt_sum _ fun l => contAt_sum _ fun ρ => hq l ρ
    have h3 : ContinuousAt (fun ε : ℝ => ε) 0 := continuousAt_id
    exact h1.fun_sub (h3.fun_mul h2)
  have h := hasDerivAt_of_eq_mul (S13b_gamFam γ y μ ν) hc
  convert h using 1
  have ht : pd2 (fun z => ∑ α, γ z α α) μ ν y = ∑ α, pd2 (fun z => γ z α α) μ ν y := pd2_trp hC μ ν
  rw [ht]
  simp only [pd_CF0, pd_br γ y hC, zero_mul, sub_zero, Fin.sum_univ_four]
  ring

theorem eqField689 : EqField689 := by
  refine ⟨fun g x hg hs hpos μ ν => ⟨R1N_eq hs μ ν, S1N_eq hg hs hpos μ ν, ?_⟩, fun γ y hC μ ν => lhs2N_eq hC μ ν,
    rhs2N_eq, fun γ y hC hs κ T μ ν => ?_, fun γ y hC hs μ ν => ?_, fun g x hc μ ν => ?_⟩
  · rw [R1N_eq hs, S1N_eq hg hs hpos, lhs2_eq_RS hs]
  · have hL0 := (Einstein1918.Gravitationswellen.eq2a γ y hC κ T μ ν).2.1
    have hR0 := (Einstein1918.Gravitationswellen.eq2a γ y hC κ T μ ν).2.2.1
    have hL : HasDerivAt (fun ε => R1N (gamFam γ ε) μ ν y + S1N (gamFam γ ε) μ ν y) (1 / 2 * lhs2N γ μ ν y) 0 := by
      rw [lhs2N_eq hC]
      convert hL0.congr_of_eventuallyEq (RS_gamFam_ev hC hs μ ν) using 1
      ring
    have hR : HasDerivAt (fun ε => rhs2 (gamFam γ ε) κ (fun a b z => ε * T a b z) μ ν y)
        (1 / 2 * rhs2N κ T μ ν y) 0 := by
      rw [rhs2N_eq]
      convert hR0 using 1
      ring
    refine ⟨hL, hR, ⟨fun ⟨D, h1, h2⟩ => ?_, fun h => ⟨_, hL, by rw [h]; exact hR⟩⟩⟩
    have e1 := h1.unique hL
    have e2 := h2.unique hR
    linarith
  · have hev : (fun ε => S1N (gamFam γ ε) μ ν y) =ᶠ[𝓝 0] fun ε => S13b (gamFam γ ε) μ ν y := by
      filter_upwards [det_gamFam_pos γ y] with ε hε
      exact S1N_eq (gamFam_cd2 hC ε) (gamFam_symm hs ε) hε μ ν
    exact (hasDerivAt_S13b γ y hC μ ν).congr_of_eventuallyEq hev
  · have hL : (fun w => Real.log (Real.sqrt (g w).det)) =ᶠ[𝓝 x] fun _ => Real.log (Real.sqrt (g x).det) :=
      hc.mono fun z hz => by simp only [hz]
    have h1 : ∀ α, pd (fun w => Real.log (Real.sqrt (g w).det)) α x = 0 := fun α => by
      rw [pd_eq_of_eventuallyEq hL, pd_const]
    have h2 : pd2 (fun w => Real.log (Real.sqrt (g w).det)) μ ν x = 0 := by
      have hev : pd (fun w => Real.log (Real.sqrt (g w).det)) μ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hc.eventually_nhds] with z hz
        have hLz : (fun w => Real.log (Real.sqrt (g w).det)) =ᶠ[𝓝 z] fun _ => Real.log (Real.sqrt (g x).det) :=
          hz.mono fun w hw => by simp only [hw]
        rw [pd_eq_of_eventuallyEq hLz, pd_const]
      show pd (pd (fun w => Real.log (Real.sqrt (g w).det)) μ) ν x = 0
      rw [pd_eq_of_eventuallyEq hev, pd_const]
    simp [S1N, h1, h2]

/-! ## The bracket of p. 690 and the −4ϰ row -/

theorem t9err_brk (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (μ ν : Fin 4) (y : Pt) :
    t9err γ' κ μ ν y = brk690 γ' μ ν y / (4 * κ) := rfl

theorem div_brk690 {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y)
    (σ : Fin 4) : ∑ α, pd (brk690 γ' σ α) α y = lhsMul γ' γ' σ y := by
  have h := eqFn_iii hC (1 / 2) (by norm_num) (fun a b z => box6 γ' a b z) (fun ϱ τ => by norm_num) σ
  have e : ∀ α, t9err γ' (1 / 2) σ α = fun z => 1 / 2 * brk690 γ' σ α z := fun α => funext fun z => by
    rw [t9err_brk]; ring
  simp only [e, pd_cmul, rhs8, ← mul_sum] at h
  simp only [lhsMul]
  linarith

theorem eqEnergy690 : EqEnergy690 := by
  refine ⟨fun γ' y hC σ => div_brk690 hC σ, fun γ' y hC σ => ?_, fun γ κ T σ y => ?_, fun γ' y hd κ T σ => ?_⟩
  · have hd : ∀ a b, DifferentiableAt ℝ (fun z => γ' z a b) y := fun a b => (hC a b).differentiableAt (by norm_num)
    have h1 : lhsMul (prime3 γ') γ' σ y
        = ∑ α, pd (brk690 γ' σ α) α y - 1 / 2 * pd (trp γ') σ y * ∑ α, box6 γ' α α y := by
      rw [div_brk690 hC]
      simp only [lhsMul, pd_prime3 hd, Fin.sum_univ_four, delta, Matrix.of_apply]
      norm_num
      ring
    refine ⟨h1, fun κ T h6 => ?_⟩
    rw [h1, sum_congr rfl fun α _ => h6 α α, ← mul_sum]
    ring
  · simp only [lhs7a, pd_gamFam, one_mul]
    ring
  · simp only [lhs7a, pd_gamFam, one_mul, pd_prime3 hd, Fin.sum_univ_four, delta, Matrix.of_apply]
    norm_num
    ring

/-! ## (10) and (11) -/

theorem diff_t9err {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y)
    (κ : ℝ) (μ ν : Fin 4) : DifferentiableAt ℝ (t9err γ' κ μ ν) y := by
  have h1 := diff_sP1 hC μ ν
  have h3 := diff_sP3 hC
  rw [t9err_fun]
  exact ((h1.sub (h1.const_mul 0)).const_mul _).sub ((h3.sub (h3.const_mul 0)).const_mul _)

theorem diff_t9 {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y)
    (κ : ℝ) (μ ν : Fin 4) : DifferentiableAt ℝ (t9 γ' κ μ ν) y := by
  have e : t9 γ' κ μ ν = brk157 γ' κ μ ν := funext fun z => ((Einstein1918.Gravitationswellen.eq8).2.1 γ' κ μ ν z).symm
  have h1 := diff_sP1 hC μ ν
  have h2 := diff_sP2 hC μ ν
  have h3 := diff_sP3 hC
  have h4 := diff_sP4 hC
  rw [e, brk157_fun]
  exact ((h1.sub (h2.const_mul _)).const_mul _).sub ((h3.sub (h4.const_mul _)).const_mul _)

theorem eq10_ii {γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hC : ∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y)
    {κ : ℝ} (hκ : κ ≠ 0) {T : Fin 4 → Fin 4 → Pt → ℝ} (hT : ∀ a b, DifferentiableAt ℝ (T a b) y)
    (h6 : ∀ ϱ τ, box6 γ' ϱ τ y = 2 * κ * T ϱ τ y) (μ : Fin 4) :
    ∑ ν, pd (fun z => T μ ν z + t9err γ' κ μ ν z) ν y
        = 1 / 4 * pd (trp γ') μ y * ∑ α, T α α y + lhs7a (gamFam (prime3 γ') 1) T μ y
      ∧ ∑ ν, pd (fun z => T μ ν z + t9 γ' κ μ ν z) ν y = lhs7a (gamFam (prime3 γ') 1) T μ y := by
  have hd : ∀ a b, DifferentiableAt ℝ (fun z => γ' z a b) y := fun a b => (hC a b).differentiableAt (by norm_num)
  have hpdT : ∀ F : Fin 4 → Pt → ℝ, (∀ ν, DifferentiableAt ℝ (F ν) y) →
      ∑ ν, pd (fun z => T μ ν z + F ν z) ν y = ∑ ν, pd (T μ ν) ν y + ∑ ν, pd (F ν) ν y := fun F hF => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun ν _ => pd_add (hT μ ν) (hF ν) ν
  have h7a : lhs7a (gamFam (prime3 γ') 1) T μ y = ∑ ν, pd (T μ ν) ν y + rhs8 (prime3 γ') T μ y := by
    simp only [lhs7a, rhs8, pd_gamFam, one_mul]
  have e9 : ∀ ν, t9 γ' κ μ ν = brk157 γ' κ μ ν := fun ν =>
    funext fun z => ((Einstein1918.Gravitationswellen.eq8).2.1 γ' κ μ ν z).symm
  refine ⟨?_, ?_⟩
  · rw [hpdT (fun ν => t9err γ' κ μ ν) (diff_t9err hC κ μ), ← eqFn_iii hC κ hκ T h6 μ, h7a]
    have := eqFn_i hd T μ
    linarith
  · rw [hpdT (fun ν => t9 γ' κ μ ν) (diff_t9 hC κ μ), h7a, eq8_i hC κ hκ T h6 μ]
    simp only [e9]

theorem hN45_fun (κ : ℝ) (a b : Fin 4) : (fun z => hN45 κ z a b)
    = fun z => (if a = 0 ∧ b = 0 then κ else 0) * z 1 ^ 2 + (if a = 1 ∧ b = 1 then κ else 0) * z 0 ^ 2 := by
  funext z
  by_cases h0 : a = 0 ∧ b = 0
  · simp [hN45, h0]
  · by_cases h1 : a = 1 ∧ b = 1 <;> simp [hN45, h0, h1]

theorem cd2_hN45 (κ : ℝ) (y : Pt) (a b : Fin 4) : ContDiffAt ℝ 2 (fun z => hN45 κ z a b) y := by
  rw [hN45_fun]; fun_prop

theorem pd_hN45 (κ : ℝ) (a b c : Fin 4) (y : Pt) : pd (fun z => hN45 κ z a b) c y
    = (if a = 0 ∧ b = 0 then κ else 0) * (if (1 : Fin 4) = c then 2 * y 1 else 0)
      + (if a = 1 ∧ b = 1 then κ else 0) * (if (0 : Fin 4) = c then 2 * y 0 else 0) := by
  rw [hN45_fun, pd_add (by fun_prop) (by fun_prop), pd_cmul, pd_cmul, pd_sq_coord, pd_sq_coord]

theorem pd2_hN45 (κ : ℝ) (a b c d : Fin 4) (y : Pt) : pd2 (fun z => hN45 κ z a b) c d y
    = (if a = 0 ∧ b = 0 then κ else 0) * (if (1 : Fin 4) = c ∧ (1 : Fin 4) = d then 2 else 0)
      + (if a = 1 ∧ b = 1 then κ else 0) * (if (0 : Fin 4) = c ∧ (0 : Fin 4) = d then 2 else 0) := by
  rw [hN45_fun, pd2_add_at (by fun_prop) (by fun_prop), pd2_cmul, pd2_cmul, pd2_sqi, pd2_sqi]

theorem eq10 : Eq10 := by
  refine ⟨t9err_brk, fun γ' y hC κ hκ T hT h6 μ => eq10_ii hC hκ hT h6 μ, fun κ hκ => ?_⟩
  have hd : ∀ (y : Pt) a b, DifferentiableAt ℝ (fun z => hN45 κ z a b) y := fun y a b =>
    (cd2_hN45 κ y a b).differentiableAt (by norm_num)
  have h4 : ∀ (μ : Fin 4) (y : Pt), div5 (hN45 κ) μ y = 0 := by
    intro μ y
    simp only [div5, pd_hN45, Fin.sum_univ_four]
    fin_cases μ <;> simp
  have h6 : ∀ (μ ν : Fin 4) (y : Pt), box6 (hN45 κ) μ ν y = 2 * κ * TN45 μ ν y := by
    intro μ ν y
    simp only [box6, pd2_hN45, Fin.sum_univ_four, TN45]
    fin_cases μ <;> fin_cases ν <;> norm_num <;> ring
  have h7 : ∀ (μ : Fin 4) (y : Pt), ∑ ν, pd (TN45 μ ν) ν y = 0 := by
    intro μ y
    exact Finset.sum_eq_zero fun ν _ => pd_const (if (μ = 0 ∧ ν = 0) ∨ (μ = 1 ∧ ν = 1) then 1 else 0) ν
  have h7a : ∀ (μ : Fin 4) (y : Pt), lhs7a (gamFam (prime3 (hN45 κ)) 1) TN45 μ y = 0 := by
    intro μ y
    simp only [lhs7a, h7, pd_gamFam, one_mul, pd_prime3 (hd y), pd_trp (hd y), pd_hN45, Fin.sum_univ_four, TN45,
      delta, Matrix.of_apply]
    fin_cases μ <;> norm_num <;> ring
  refine ⟨h4, h6, h7, h7a, fun y => ?_⟩
  have h := (eq10_ii (T := TN45) (fun a b => cd2_hN45 κ y a b) hκ (fun a b => differentiableAt_const _)
    (fun ϱ τ => h6 ϱ τ y) 0).1
  rw [h, h7a, pd_trp (hd y), Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [pd_hN45, TN45]
  norm_num
  ring

/-! ## The momentum-energy law and (7a) -/

theorem eq7a : Eq7a := by
  refine ⟨fun γ T y μ σ => ?_, Einstein1918.Gravitationswellen.eqEnergy157.2.1,
    fun γ ε ϱ σ μ y => pd_gamFam γ ε ϱ σ μ y, fun γ T hT μ y => ?_, fun γ T ε μ y => ?_⟩
  · have hdc : ContinuousAt (fun ε => (gamFam γ ε y).det) 0 := (hasDerivAt_det_gamFam γ y).continuousAt
    have hc : ContinuousAt (fun ε => Real.sqrt (gamFam γ ε y).det * ∑ α, (gamFam γ ε y)⁻¹ σ α * T α μ y) 0 :=
      (Real.continuous_sqrt.continuousAt.comp hdc).mul
        (contAt_sum _ fun α => (contAt_inv_gamFam γ y σ α).mul continuousAt_const)
    have h := hasDerivAt_of_eq_mul
      (f := fun ε => Real.sqrt (gamFam γ ε y).det * ∑ α, (gamFam γ ε y)⁻¹ σ α * (ε * T α μ y))
      (fun ε => by simp only [mul_sum]; exact sum_congr rfl fun α _ => by ring) hc
    convert h using 1
    simp [det_gamFam_zero, inv_gamFam0, Matrix.neg_apply, Matrix.one_apply]
  · have e : ∀ σ, (fun z => T σ μ z) = T μ σ := fun σ => funext fun z => hT σ μ z
    simp only [lhs7a, pd_gamFam, one_mul, pd_neg, e, neg_mul, sum_neg_distrib]
    ring
  · simp only [lhs7a, pd_cmul, pd_gamFam, Fin.sum_univ_four]
    ring

/-! ## (12), (13), (14) -/

theorem eq12 : Eq12 := by
  refine ⟨Einstein1918.Gravitationswellen.eq10.1, fun μ => ?_, Einstein1918.Gravitationswellen.eq10.2.2⟩
  fin_cases μ <;> simp [uC]

theorem eq13 : Eq13 := by
  intro κ ρ₀ R hρ hR
  have hπ := Real.pi_pos
  have h11 := Einstein1918.Gravitationswellen.eq11 κ ρ₀ R hρ hR
  refine ⟨h11, fun hκ x hx => ?_, fun x hx => ?_⟩
  · rw [(h11.2.2 x hx).1]
    intro h
    have hr : 0 < rr x := hR.trans hx
    have hM : ballMass ρ₀ R ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) hρ) (pow_ne_zero 3 hR.ne')
    have h0 : κ / (2 * Real.pi) * (ballMass ρ₀ R / rr x) ≠ 0 :=
      mul_ne_zero (div_ne_zero hκ (by positivity)) (div_ne_zero hM hr.ne')
    exact h0 (by linarith)
  · have h := ((Einstein1918.Gravitationswellen.eq11 κ (-ρ₀) R (neg_ne_zero.2 hρ) hR).2.2 x hx).1
    rw [gp11_apply] at h
    simp only [and_self, ite_true, neg_neg] at h
    rw [h]
    simp only [ballMass]
    ring

theorem eq14 : Eq14 := by
  intro x hx
  have hπ := Real.pi_ne_zero
  have hdS := Einstein1918.Gravitationswellen.eq11a.2
  refine ⟨fun A => hdS A x, fun A a => ?_, fun κ M => ?_, fun κ M => ⟨fun i hi => ?_, ?_⟩⟩
  · rw [hdS]
    constructor
    · intro h
      have h0 := congrFun (congrFun h 0) 0
      have h3 := congrFun (congrFun h 3) 3
      simp [deSitter, printed14] at h0 h3
      have ha : a = 0 := by linarith
      refine ⟨?_, ha⟩
      rw [ha] at h0
      have : A / (2 * rr x) = 0 := by linarith
      simpa [hx] using this
    · rintro ⟨rfl, rfl⟩
      simp [deSitter, printed14]
  · rw [hdS]
    arith_congr
    field_simp
    ring
  · rw [hdS]
    fin_cases i <;> simp_all [deSitter, printed14] <;> field_simp <;> ring
  · rw [hdS]
    simp [deSitter, printed14]
    field_simp
    ring

/-! ## Further lemmas -/

open Einstein1915.Nov4 (pd_inv)
open Einstein1915.Nov18 (pd_coord)
open Einstein1918.Gravitationswellen (pd_comp_coord)

/-! ## The exact law of p. 691 and (7a) -/

/-- The exact momentum-energy law of p. 691, with √g for √−g (the Readings of `Statements45`), is minus the left side of
(7a), exactly, when the T_μσ of (7a) is −√g T_μ^σ = −√g Σ_α g^σα T_αμ under the derivative and
√g T^ϱσ = √g Σ_pq g^pϱ g^σq T_pq in the second term (for symmetric g the contravariant density): wherever g is
differentiable at y and invertible near y, by ∂g^ϱσ/∂x_μ = −Σ_pq g^ϱp ∂g_pq/∂x_μ g^qσ (4 November 1915's `pd_inv`).
Both densities have the first-order part T along `gamFam` (`Eq7a` (i), `Eq12` (i)). -/
theorem exact_law_lhs7a {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt} (hU : IsOpen U) (hy : y ∈ U)
    (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) y) (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (T : Fin 4 → Fin 4 → Pt → ℝ) (μ : Fin 4) :
    ∑ σ, pd (fun z => Real.sqrt (g z).det * ∑ α, (g z)⁻¹ σ α * T α μ z) σ y
        + 1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => (g z)⁻¹ ϱ σ) μ y * Real.sqrt (g y).det * T ϱ σ y
      = -(∑ σ, pd (fun z => -(Real.sqrt (g z).det * ∑ α, (g z)⁻¹ σ α * T α μ z)) σ y
          + 1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => g z ϱ σ) μ y
              * (Real.sqrt (g y).det * ∑ p, ∑ q, (g y)⁻¹ p ϱ * (g y)⁻¹ σ q * T p q y)) := by
  simp only [pd_neg, sum_neg_distrib, pd_inv hU hy hg hdet]
  simp only [Fin.sum_univ_four]
  ring

/-- γ₁₁ = x₁, all other γ_μν 0 (Lean's entry 0 0 is `z 0`): the field (x). -/
noncomputable def hR45 : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![z 0, 0, 0, 0]

/-- T₁₁ = 1, all other T_μν 0. -/
noncomputable def TR45 : Fin 4 → Fin 4 → Pt → ℝ := fun a b _ => if a = 0 ∧ b = 0 then 1 else 0

theorem gamFam_hR45 (ε : ℝ) (z : Pt) : gamFam hR45 ε z = Matrix.diagonal ![-1 + ε * z 0, -1, -1, -1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [gamFam, hR45, Matrix.diagonal]

theorem det_gR (ε : ℝ) (z : Pt) : (gamFam hR45 ε z).det = 1 - ε * z 0 := by
  rw [gamFam_hR45, Matrix.det_diagonal, Fin.prod_univ_four]
  simp
  ring

theorem inv_gR (ε : ℝ) : ∀ᶠ z in 𝓝 (0 : Pt),
    (gamFam hR45 ε z)⁻¹ = Matrix.diagonal ![(-1 + ε * z 0)⁻¹, -1, -1, -1] := by
  have hU : IsOpen {z : Pt | ε * z 0 < 1} := isOpen_lt (continuous_const.mul (continuous_apply 0)) continuous_const
  filter_upwards [hU.mem_nhds (by simp : (0 : Pt) ∈ {z : Pt | ε * z 0 < 1})] with z hz
  have hz' : ε * z 0 < 1 := hz
  have h0 : -1 + ε * z 0 ≠ 0 := by linarith
  rw [gamFam_hR45]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  arith_congr
  ext i
  fin_cases i <;> simp [inv_mul_cancel₀ h0]

theorem hasDerivAt_sqrtR (ε : ℝ) : HasDerivAt (fun t : ℝ => Real.sqrt (1 - ε * t)) (-ε / 2) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - ε * t) (-ε) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ε).const_sub 1
  simpa using h1.sqrt (by simp)

theorem hasDerivAt_invR (ε : ℝ) : HasDerivAt (fun t : ℝ => (-1 + ε * t)⁻¹) (-ε) 0 := by
  have h2 : HasDerivAt (fun t : ℝ => -1 + ε * t) ε 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ε).const_add (-1)
  have h3 := h2.inv (c := fun t : ℝ => -1 + ε * t) (by simp)
  have e : -ε / (-1 + ε * 0) ^ 2 = -ε := by simp
  rw [e] at h3
  exact h3

/-- An example: for γ₁₁ = x₁ and T₁₁ = 1 (all other components 0), along g = −δ + εγ with the energy tensor εT, at the
origin and μ = 1, for every ε: (i) the left side of the exact momentum-energy law of p. 691 (with √g) is −ε²; (ii) the
left side of (7a) is ε²/2, so the law with each factor at its lowest order (`Eq7a` (iii)), minus (7a), is −ε²/2; (iii)
the difference −ε²/2 is ε² Σ_σ ∂Q_σ1/∂x_σ, Q_σμ = ½ Σ_α γ_αα T_σμ − Σ_α γ_σα T_αμ: the divergence of the second-order
part of √g T_μ^σ, which the factorwise replacement drops. So (7a) with the covariant T_μν is not the exact law in the
second order; with the densities of `exact_law_lhs7a` it is. -/
theorem exact_law_gap (ε : ℝ) :
    ∑ σ, pd (fun z => Real.sqrt (gamFam hR45 ε z).det * ∑ α, (gamFam hR45 ε z)⁻¹ σ α * (ε * TR45 α 0 z)) σ 0
        + 1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => (gamFam hR45 ε z)⁻¹ ϱ σ) 0 0 * Real.sqrt (gamFam hR45 ε 0).det
            * (ε * TR45 ϱ σ 0) = -ε ^ 2
    ∧ lhs7a (gamFam hR45 ε) (fun a b z => ε * TR45 a b z) 0 0 = ε ^ 2 / 2
    ∧ ∑ σ, pd (fun z => 1 / 2 * (∑ a, hR45 z a a) * TR45 σ 0 z - ∑ a, hR45 z σ a * TR45 a 0 z) σ 0 = -1 / 2 := by
  have hinv := inv_gR ε
  -- the divergence term: only σ = 0 contributes
  have hF0 : (fun z => Real.sqrt (gamFam hR45 ε z).det * ∑ α, (gamFam hR45 ε z)⁻¹ 0 α * (ε * TR45 α 0 z))
      =ᶠ[𝓝 0] fun z => Real.sqrt (1 - ε * z 0) * ((-1 + ε * z 0)⁻¹ * ε) := by
    filter_upwards [hinv] with z hz
    rw [det_gR, hz]
    simp [TR45, Matrix.diagonal]
  have hF : ∀ σ : Fin 4, σ ≠ 0 → (fun z => Real.sqrt (gamFam hR45 ε z).det
      * ∑ α, (gamFam hR45 ε z)⁻¹ σ α * (ε * TR45 α 0 z)) =ᶠ[𝓝 0] fun _ => 0 := by
    intro σ hσ
    filter_upwards [hinv] with z hz
    rw [hz]
    fin_cases σ
    · exact absurd rfl hσ
    all_goals simp [TR45, Matrix.diagonal]
  have hd0 : pd (fun z : Pt => Real.sqrt (1 - ε * z 0) * ((-1 + ε * z 0)⁻¹ * ε)) 0 0 = -ε ^ 2 / 2 := by
    have h : HasDerivAt (fun t : ℝ => Real.sqrt (1 - ε * t) * ((-1 + ε * t)⁻¹ * ε))
        (-ε / 2 * ((-1 + ε * 0)⁻¹ * ε) + Real.sqrt (1 - ε * 0) * (-ε * ε)) 0 :=
      (hasDerivAt_sqrtR ε).mul ((hasDerivAt_invR ε).mul_const ε)
    rw [pd_comp_coord (g := fun t => Real.sqrt (1 - ε * t) * ((-1 + ε * t)⁻¹ * ε)) (i := 0)
      (by simpa using h.differentiableAt) 0]
    simp only [ite_true, Pi.zero_apply]
    rw [h.deriv]
    simp
    ring
  have hdiv : ∑ σ, pd (fun z => Real.sqrt (gamFam hR45 ε z).det
      * ∑ α, (gamFam hR45 ε z)⁻¹ σ α * (ε * TR45 α 0 z)) σ 0 = -ε ^ 2 / 2 := by
    rw [Fin.sum_univ_four, pd_eq_of_eventuallyEq hF0, pd_eq_of_eventuallyEq (hF 1 (by decide)),
      pd_eq_of_eventuallyEq (hF 2 (by decide)), pd_eq_of_eventuallyEq (hF 3 (by decide)), hd0, pd_const, pd_const,
      pd_const]
    ring
  -- the second term: only ϱ = σ = 0 contributes
  have hG : (fun z => (gamFam hR45 ε z)⁻¹ 0 0) =ᶠ[𝓝 0] fun z : Pt => (-1 + ε * z 0)⁻¹ := by
    filter_upwards [hinv] with z hz
    rw [hz]
    simp [Matrix.diagonal]
  have hg0 : pd (fun z => (gamFam hR45 ε z)⁻¹ 0 0) 0 0 = -ε := by
    rw [pd_eq_of_eventuallyEq hG 0,
      pd_comp_coord (g := fun t => (-1 + ε * t)⁻¹) (i := 0) (by simpa using (hasDerivAt_invR ε).differentiableAt) 0]
    simp only [ite_true, Pi.zero_apply]
    exact (hasDerivAt_invR ε).deriv
  have hforce : 1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => (gamFam hR45 ε z)⁻¹ ϱ σ) 0 0 * Real.sqrt (gamFam hR45 ε 0).det
      * (ε * TR45 ϱ σ 0) = -ε ^ 2 / 2 := by
    simp only [Fin.sum_univ_four, TR45, det_gR]
    simp only [hg0]
    norm_num
    ring
  refine ⟨by rw [hdiv, hforce]; ring, ?_, ?_⟩
  · have hh : pd (fun z => hR45 z 0 0) 0 0 = 1 := by
      have e : (fun z => hR45 z 0 0) = fun z : Pt => z 0 := by funext z; simp [hR45]
      rw [e, pd_coord]; simp
    simp only [lhs7a, Fin.sum_univ_four, pd_gamFam, TR45]
    norm_num
    rw [hh]
    simp [pd_const]
    ring
  · have e0 : (fun z => 1 / 2 * (∑ a, hR45 z a a) * TR45 0 0 z - ∑ a, hR45 z 0 a * TR45 a 0 z)
        = fun z : Pt => -(1 / 2) * z 0 := by
      funext z; simp [hR45, TR45, Fin.sum_univ_four, Matrix.diagonal]; ring
    have e1 : ∀ σ : Fin 4, σ ≠ 0 →
        (fun z => 1 / 2 * (∑ a, hR45 z a a) * TR45 σ 0 z - ∑ a, hR45 z σ a * TR45 a 0 z) = fun _ => 0 := by
      intro σ hσ; funext z
      fin_cases σ
      · exact absurd rfl hσ
      all_goals simp [hR45, TR45, Fin.sum_univ_four, Matrix.diagonal]
    rw [Fin.sum_univ_four, e0, e1 1 (by decide), e1 2 (by decide), e1 3 (by decide), pd_cmul, pd_coord]
    simp [pd_const]
    norm_num

/-! ## The witness of `Eq10` (iii) with t of (9) of 1918 -/

/-- A direct check: for ϰ ≠ 0 the witness `hN45 ϰ`, `TN45` of `Eq10` (iii), for which (10) with t of (11) fails by ϰx₁
at μ = 1, satisfies (10) with t of (9) of 1918 at every point and every μ (`Eq10` (ii), second conjunct, with (7a) for
the witness). -/
theorem witness_t9_conserved (κ : ℝ) (hκ : κ ≠ 0) (μ : Fin 4) (y : Pt) :
    ∑ ν, pd (fun z => TN45 μ ν z + t9 (hN45 κ) κ μ ν z) ν y = 0 := by
  have hw := eq10.2.2 κ hκ
  rw [(eq10.2.1 (hN45 κ) y (fun a b => cd2_hN45 κ y a b) κ hκ TN45 (fun a b => differentiableAt_const _)
    (fun ϱ τ => hw.2.1 ϱ τ y) μ).2]
  exact hw.2.2.2.1 μ y

/-! ## Determinants of the printed (14) and of (11a) of 1918 -/

/-- The printed (14), all four entries −1 − a, has |g_μν| = (1 + a)⁴ = 1 + 4a + …, the array (11a) of 1918 (`deSitter`)
has (1 + a)³(1 − a) = 1 + 2a + …: neither satisfies |g_μν| = 1 in first order for a ≠ 0 (the header of `Statements45`,
"g = |g_μν| = −1"). -/
theorem det_printed14 (a : ℝ) : (printed14 a).det = (1 + a) ^ 4 := by
  rw [printed14, Matrix.det_diagonal, Fin.prod_univ_four]
  simp
  ring

theorem det_deSitter (a : ℝ) : (deSitter a).det = (1 + a) ^ 3 * (1 - a) := by
  rw [deSitter, Matrix.det_diagonal, Fin.prod_univ_four]
  simp
  ring

/-! ## The hypotheses of `Eq3` (ii) and `Eq7` (ii) -/

/-- γ′₁₁ = x₁², all other components 0. -/
noncomputable def hG45 : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![z 0 ^ 2, 0, 0, 0]

theorem hG45_fun (a b : Fin 4) : (fun z => hG45 z a b) = fun z => (if a = 0 ∧ b = 0 then 1 else 0) * z 0 ^ 2 := by
  funext z
  fin_cases a <;> fin_cases b <;> simp [hG45, Matrix.diagonal]

/-- An example: (4) at a point does not give the reduction of `Eq3` (ii). For γ′₁₁ = x₁² and ψ = 0, Σ_α ∂γ′_μα/∂x_α = 0
at the origin for every μ, while the left side of (2) for γ of (3) exceeds the substituted row there by 4 at μ = ν = 1
(the two sums Σ_α ∂²γ′_1α/∂x_1∂x_α that (4) near the point kills). -/
theorem eq3_ii_needs_nhds :
    (∀ μ, div5 hG45 μ 0 = 0) ∧ lhs2N (sub3 hG45 fun _ => 0) 0 0 0 = row689 hG45 (fun _ => 0) 0 0 0 + 4 := by
  have hC : ∀ a b, ContDiffAt ℝ 2 (fun z => hG45 z a b) 0 := fun a b => by rw [hG45_fun]; fun_prop
  refine ⟨fun μ => ?_, ?_⟩
  · simp only [div5, hG45_fun, pd_cmul, Fin.sum_univ_four]
    simp only [Einstein1916.Grundlage.pd_sq_coord]
    simp
  · rw [(eq3 hG45 (fun _ => 0) 0 hC contDiffAt_const).1 0 0]
    simp only [hG45_fun, pd2_cmul, pd2_sqi, Fin.sum_univ_four]
    norm_num
    ring

/-- T₁₁ = x₁, all other T_μν 0. -/
noncomputable def TK45 : Fin 4 → Fin 4 → Pt → ℝ := fun a b z => if a = 0 ∧ b = 0 then z 0 else 0

/-- An example: ϰ ≠ 0 is needed in `Eq7` (ii). For ϰ = 0 the zero field γ′ = 0 satisfies (4) and (6) with T₁₁ = x₁
everywhere, while Σ_ν ∂T_1ν/∂x_ν = 1. -/
theorem eq7_ii_needs_kappa :
    (∀ (μ : Fin 4) (z : Pt), div5 (fun _ => 0) μ z = 0)
    ∧ (∀ (μ ν : Fin 4) (z : Pt), box6 (fun _ => 0) μ ν z = 2 * 0 * TK45 μ ν z)
    ∧ ∀ y : Pt, ∑ ν, pd (TK45 0 ν) ν y = 1 := by
  refine ⟨fun μ z => ?_, fun μ ν z => ?_, fun y => ?_⟩
  · simp only [div5, Matrix.zero_apply]; simp [pd_const]
  · have e : ∀ a : Fin 4, pd (fun _ : Pt => (0 : ℝ)) a = fun _ => 0 := fun a => funext fun w => pd_const 0 a
    simp only [box6, Matrix.zero_apply, Einstein1915.Nov4.pd2, e, pd_const]
    simp
  · have e0 : TK45 0 0 = fun z : Pt => z 0 := by funext z; simp [TK45]
    have e1 : ∀ ν : Fin 4, ν ≠ 0 → TK45 0 ν = fun _ => 0 := fun ν hν => by funext z; simp [TK45, hν]
    rw [Fin.sum_univ_four, e0, e1 1 (by decide), e1 2 (by decide), e1 3 (by decide), pd_coord]
    simp [pd_const]

end Einstein1916.Naeherung
