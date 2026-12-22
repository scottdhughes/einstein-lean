import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Hamilton1916.Proofs51

/-!
# Proofs for *Hamiltonsches Prinzip und allgemeine Relativitätstheorie* (1916), footnote 2 of p. 1113, (16)–(22), leg 51

The eight Props of `Statements51b.lean` (the field level, with the 1918 *Energiesatz*'s use of the paper), in five
parts, after the four lemmas at the head of `Proofs51.lean` (imported). Part G uses the two jet lemmas of
`Proofs51.lean` (`differentiableAt_GsG`, `hasDerivAt_GsG_line`), `eq15` and `eq17`; Part H uses `eq15`, `eq18`, `eq21`;
Part K uses `eq18`, `eq21`, `eq1116`, `eq1918`. Each part keeps its own opens.

* Footnote 2 of p. 1113 (Part B): ∂(√−g g^{μν})/∂x_c in Christoffel symbols through leg 27's `eq34` and `eq29a`, the
  divergence of V (`jb_pd_Vfn`), and `eqFn1113`, a ring identity after the expansion of B_μν.
* (17) and (16) (Part F): the components of ∂𝔊*/∂g^{μσ}_α g^{μν} are C² where the field is C³ (`jf_contDiffOn_Bfd`,
  through `jf_dFd_field` and `dFd_eq_dGg`); from the bracket in Christoffel symbols (`jf_Bfd_contract`), its part
  symmetric in (α, ν) is ∂_σ(√−g g^{αν}) − ½ δ^ν_σ Σ_r ∂_r(√−g g^{rα}) − ½ δ^α_σ Σ_r ∂_r(√−g g^{rν}), times 1/ϰ
  (`jf_Bfd_symm`), and the double divergence, which sees only that part, cancels by the symmetry of the third
  derivatives (`jf_pd3_rotate`, `jf_double_div`); `eq17`. Two partial integrations with the support of Δx inside U
  (`jf_integral_pd2_mul`) give `eq16` from `eq17`.
* (18), the display before (22), and (21) (Part G): the smoothness of g^{μν}, √−g and the bracket on U
  (`jg_gup_contDiffAt`, `jg_dFd_contDiffAt`), the first expression of (20) and (7) contracted with g^{μσ} (`eq18`, with
  the two expressions of (20) equal by `eq15`); the derivative of 𝔊* along the field by the chain rule through
  `differentiableAt_GsG` (`jg_fderiv_GsG`, `jg_pd_GsG`) and (7) contracted with g^{μν}_σ (`eq1116`); the divergence of
  (18) with `eq17` (`eq21`).
* The 1918 use (Part H): (A) the bracket is leg 53's `S23` (`jh_Bfd`), (B) the 1918 𝔱 of (19) is the last expression of
  (20) (`jh_t20`, `jh_t19`, through the trace of `dG19a`), (C) the 1918 𝔘 is (2)'s right side (`jh_Ucx`), (D) (23) and
  (1) from `eq18` and `eq21`; `eq1918`.
* (22) (Part K): 𝔗_μν of (22) through (19) (`jk_Tlow_T19`), the + form from `eq21` and `eq1116` (`jk_eq22_general`), the
  printed form ⟺ g^{μν}_σ 𝔗_μν = 0; the witness, leg 52's `gPol 1` on its box at σ = 0, y = (π/4, π/2, 0, 0), with m the
  field's own left side of (7): the printed left side is 2 there (`jk_t20a_pol`, `jk_div_t20a_pol`, through leg 52's
  `t2_pol`); `eq22`.

* A further theorem (Part R): (3) under the page's boundary condition (p. 1112), on a box with h = 0 and fderiv h = 0 at
  every boundary point, where `Eq2` (B) takes compact support. By `eq2` (A) the difference of the two integrands is the
  divergence of Wdiv(g + εh) − Wdiv(g), which depends only on the 1-jet and so vanishes on the boundary; the divergence
  theorem on the box (`jr_integral_divergence_box_eq_zero`) gives 0; `eq2_box`.

`#print axioms` of each of the eight and of `eq2_box`: `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd pd2 ΓJ)
open Einstein1916.Grundlage (gup sqrtg chr23 B43 B44)
open Einstein1918.Energiesatz (sG PG GsG chrG dGg gupd Pbr S23 t19 t1 t2 Ucx Gstar dl eqJet23_jet eqJet23_field
  dGg_symm)

/-! ## B: footnote 2 of p. 1113 -/

section PartB

open Einstein1915.Nov4 (pd_sum pd_mul pd_sub)
open Einstein1916.Grundlage (diff_gup diff_sqrtg differentiableAt_chr23 chr23_symm
  gup_symm eq29a eq34 sqrtg_pos)

lemma jb_pd_Vfn {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) (hn : (g y).det < 0)
    (α c : Fin 4) :
    pd (Vfn g α) c y =
      (∑ μ, ((sqrtg g y * gup (g y) α μ) * (∑ β, pd (chr23 g μ β β) c y)
        + (∑ β, chr23 g μ β β y) * pd (fun z => sqrtg g z * gup (g z) α μ) c y))
      - (∑ μ, ∑ ν, ((sqrtg g y * gup (g y) μ ν) * pd (chr23 g μ ν α) c y
        + chr23 g μ ν α y * pd (fun z => sqrtg g z * gup (g z) μ ν) c y)) := by
  have hg1 : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y :=
    fun μ ν => (hg μ ν).differentiableAt (by norm_num)
  have hD := fun μ ν => (diff_sqrtg hg1 hn).fun_mul (diff_gup hg1 hn.ne μ ν)
  have hC := differentiableAt_chr23 hg hn.ne
  have hA := fun μ => DifferentiableAt.fun_sum (fun β (_ : β ∈ (univ : Finset (Fin 4))) => hC μ β β)
  have hV : Vfn g α = fun z =>
      (∑ μ, (sqrtg g z * gup (g z) α μ) * ∑ β, chr23 g μ β β z)
      - ∑ μ, ∑ ν, (sqrtg g z * gup (g z) μ ν) * chr23 g μ ν α z := by
    funext z
    simp only [Vfn, mul_sub, mul_sum, mul_assoc]
  rw [hV, pd_sub (DifferentiableAt.fun_sum (fun μ _ => (hD α μ).fun_mul (hA μ)))
    (DifferentiableAt.fun_sum (fun μ _ =>
      DifferentiableAt.fun_sum (fun ν _ => (hD μ ν).fun_mul (hC μ ν α))))]
  apply congrArg₂ (fun a b : ℝ => a - b)
  · rw [pd_sum (fun μ => (hD α μ).fun_mul (hA μ))]
    refine sum_congr rfl fun μ _ => ?_
    rw [pd_mul (hD α μ) (hA μ), pd_sum (fun β => hC μ β β)]
  · rw [pd_sum (fun μ => DifferentiableAt.fun_sum (fun ν _ => (hD μ ν).fun_mul (hC μ ν α)))]
    refine sum_congr rfl fun μ _ => ?_
    rw [pd_sum (fun ν => (hD μ ν).fun_mul (hC μ ν α))]
    exact sum_congr rfl fun ν _ => pd_mul (hD μ ν) (hC μ ν α) c

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
/-- Footnote 2 of p. 1113. -/
theorem eqFn1113 : EqFn1113 := by
  intro g U y ⟨hU, hg, hs, hn⟩ hy
  have hg2 : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y :=
    fun μ ν => (hg μ ν).contDiffAt (hU.mem_nhds hy)
  have hg1 : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y :=
    fun μ ν => (hg2 μ ν).differentiableAt (by norm_num)
  have hsg : sqrtg g y ≠ 0 := (sqrtg_pos (hn y hy)).ne'
  have hd (c : Fin 4) : pd (sqrtg g) c y = sqrtg g y * ∑ β, chr23 g c β β y := by
    have h := eq29a g U y hU hy hs hg1 (hn y hy) c
    have ht : (∑ β, chr23 g β c β y) = ∑ β, chr23 g c β β y :=
      sum_congr rfl fun β _ => chr23_symm hU hy hs β c β
    rw [ht] at h
    have h' := congrArg (fun r : ℝ => sqrtg g y * r) h
    simpa only [← mul_assoc, mul_inv_cancel₀ hsg, one_mul] using h'
  have hD (μ ν c : Fin 4) :
      pd (fun z => sqrtg g z * gup (g z) μ ν) c y =
        sqrtg g y * ((∑ β, chr23 g c β β y) * gup (g y) μ ν
          - ((∑ β, gup (g y) μ β * chr23 g β c ν y)
            + ∑ β, gup (g y) ν β * chr23 g β c μ y)) := by
    rw [pd_mul (diff_sqrtg hg1 (hn y hy)) (diff_gup hg1 (hn y hy).ne μ ν),
      hd, eq34 g U y hU hy hs hg1 (hn y hy).ne]
    ring
  simp only [Gsc, B44, B43, Pbr, jb_pd_Vfn hg2 (hn y hy), hD]
  simp only [Fin.sum_univ_four]
  simp only [gup_symm (g y) (hs y hy), chr23_symm hU hy hs]
  ring

end PartB

/-! ## F: (17) and (16) -/

section PartF

open Einstein1915.Nov4 (pd_eq_of_eventuallyEq pd_const pd_add pd_sub pd_neg pd_const_mul
  pd_mul pd_sum pd2_comm differentiableAt_pd)
open Einstein1916.Grundlage (gup_symm g_gup gup_g diff_gup diff_sqrtg chr23_symm)

lemma jf_contDiffOn_det {n : WithTop ℕ∞} {m : ℕ}
    {g : Pt → Matrix (Fin m) (Fin m) ℝ} {U : Set Pt}
    (hg : ∀ i j, ContDiffOn ℝ n (fun z => g z i j) U) :
    ContDiffOn ℝ n (fun z => (g z).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun p _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hg _ _)

lemma jf_contDiffOn_gup {n : WithTop ℕ∞} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Pt} (hg : ∀ i j, ContDiffOn ℝ n (fun z => g z i j) U)
    (hd : ∀ z ∈ U, (g z).det ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ n (fun z => gup (g z) i j) U := by
  change ContDiffOn ℝ n (fun z => (-1 : ℝ) ^ (i.val + j.val) *
    ((g z).submatrix i.succAbove j.succAbove).det / (g z).det) U
  exact (contDiffOn_const.mul (jf_contDiffOn_det fun a b => hg _ _)).div
    (jf_contDiffOn_det hg) hd

lemma jf_contDiffOn_sqrtg {n : WithTop ℕ∞} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Pt} (hg : ∀ i j, ContDiffOn ℝ n (fun z => g z i j) U)
    (hd : ∀ z ∈ U, (g z).det < 0) : ContDiffOn ℝ n (sqrtg g) U :=
  (jf_contDiffOn_det hg).neg.sqrt fun z hz => neg_ne_zero.mpr (hd z hz).ne

lemma jf_contDiffOn_pd {n m : WithTop ℕ∞} {f : Pt → ℝ} {U : Set Pt}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hmn : m + 1 ≤ n) (a : Fin 4) :
    ContDiffOn ℝ m (pd f a) U :=
  (hf.fderiv_of_isOpen hU hmn).clm_apply contDiffOn_const

lemma jf_contDiffOn_chr23 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (h : Fld 3 g U) (a b c : Fin 4) : ContDiffOn ℝ 2 (chr23 g a b c) U := by
  have hG := fun i j => (h.2.1 i j).of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hD := fun i j k => jf_contDiffOn_pd (h.2.1 i j) h.1
    (show (2 : WithTop ℕ∞) + 1 ≤ 3 by norm_num) k
  unfold chr23 Einstein1915.Nov4.br
  exact ContDiffOn.sum fun i _ =>
    (jf_contDiffOn_gup hG (fun z hz => (h.2.2.2 z hz).ne) _ _).mul
      (contDiffOn_const.mul (((hD _ _ _).add (hD _ _ _)).sub (hD _ _ _)))

lemma jf_dFd_field (κ lam : ℝ) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Pt} (hκ : κ ≠ 0) (h : Fld 3 g U) {y : Pt} (hy : y ∈ U)
    (μ ν α : Fin 4) :
    dFd (GsG κ lam) (gup (g y)) (gupd g y) μ ν α =
      sqrtg g y * (1 / (2 * κ) * ((∑ β, chr23 g μ β β y) * dl α ν +
        (∑ β, chr23 g ν β β y) * dl α μ) - 1 / κ * chr23 g μ ν α y -
        1 / (2 * κ) * g y μ ν * ((∑ ρ, gup (g y) ρ α * ∑ β, chr23 g ρ β β y) -
          ∑ ρ, ∑ τ, gup (g y) ρ τ * chr23 g ρ τ α y)) := by
  have hC1 := fun i j => (h.2.1 i j).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hGs := gup_symm (g y) (h.2.2.1 y hy)
  have hD : ∀ a i j, gupd g y a i j = gupd g y a j i := by
    intro a i j
    exact pd_eq_of_eventuallyEq
      (Einstein1916.Grundlage.ev_gup_symm h.1 hy h.2.2.1 i j) a
  have hdet : (gup (g y)).det < 0 := by
    rw [Einstein1916.Grundlage.det_gup, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_lt_zero.mpr (h.2.2.2 y hy)
  rw [dFd_eq_dGg κ lam _ _ μ ν α hκ hdet hGs hD]
  exact (eqJet23_field κ lam g U y h.1 hy hC1 h.2.2.1 h.2.2.2).2 μ ν α

lemma jf_contDiffOn_Bfd (κ lam : ℝ) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Pt} (hκ : κ ≠ 0) (h : Fld 3 g U) (α ν σ : Fin 4) :
    ContDiffOn ℝ 2 (Bfd κ lam g α ν σ) U := by
  have hG := fun i j => (h.2.1 i j).of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hI := jf_contDiffOn_gup hG (fun z hz => (h.2.2.2 z hz).ne)
  have hS := jf_contDiffOn_sqrtg hG h.2.2.2
  have hC := jf_contDiffOn_chr23 h
  have hD : ∀ μ σ α, ContDiffOn ℝ 2 (fun y =>
      sqrtg g y * (1 / (2 * κ) * ((∑ β, chr23 g μ β β y) * dl α σ +
        (∑ β, chr23 g σ β β y) * dl α μ) - 1 / κ * chr23 g μ σ α y -
        1 / (2 * κ) * g y μ σ * ((∑ ρ, gup (g y) ρ α * ∑ β, chr23 g ρ β β y) -
          ∑ ρ, ∑ τ, gup (g y) ρ τ * chr23 g ρ τ α y))) U := by
    intro μ σ α
    fun_prop
  exact (ContDiffOn.sum (s := univ) fun μ _ => (hD μ σ α).mul (hI μ ν)).congr
    fun y hy => by simp only [Bfd, jf_dFd_field κ lam hκ h hy]

lemma jf_pd_sqrtg {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (h : Fld 3 g U) {y : Pt} (hy : y ∈ U) (c : Fin 4) :
    pd (sqrtg g) c y = sqrtg g y * ∑ β, chr23 g c β β y := by
  have hg := fun i j => ((h.2.1 i j).contDiffAt (h.1.mem_nhds hy)).differentiableAt
    (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have he := Einstein1916.Grundlage.eq29a g U y h.1 hy h.2.2.1 hg (h.2.2.2 y hy) c
  have hs : sqrtg g y ≠ 0 := (Einstein1916.Grundlage.sqrtg_pos (h.2.2.2 y hy)).ne'
  calc
    _ = sqrtg g y * ((sqrtg g y)⁻¹ * pd (sqrtg g) c y) := by
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    _ = sqrtg g y * ∑ β, chr23 g β c β y := by rw [he]
    _ = _ := by
      arith_congr
      exact sum_congr rfl fun β _ => chr23_symm h.1 hy h.2.2.1 β c β

lemma jf_pd_density {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (h : Fld 3 g U) {y : Pt} (hy : y ∈ U) (i j c : Fin 4) :
    pd (fun z => sqrtg g z * gup (g z) i j) c y = sqrtg g y *
      ((∑ β, chr23 g c β β y) * gup (g y) i j -
        ((∑ τ, gup (g y) i τ * chr23 g τ c j y) +
          ∑ τ, gup (g y) j τ * chr23 g τ c i y)) := by
  have hg := fun a b => ((h.2.1 a b).contDiffAt (h.1.mem_nhds hy)).differentiableAt
    (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  rw [pd_mul (diff_sqrtg hg (h.2.2.2 y hy)) (diff_gup hg (h.2.2.2 y hy).ne i j),
    jf_pd_sqrtg h hy, Einstein1916.Grundlage.eq34 g U y h.1 hy h.2.2.1 hg (h.2.2.2 y hy).ne]
  ring

lemma jf_div_density {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (h : Fld 3 g U) {y : Pt} (hy : y ∈ U) (a : Fin 4) :
    ∑ r, pd (fun z => sqrtg g z * gup (g z) r a) r y =
      -sqrtg g y * ∑ r, ∑ t, gup (g y) r t * chr23 g r t a y := by
  have hV : (∑ r, ∑ t, gup (g y) a t * chr23 g t r r y) =
      ∑ t, (∑ r, chr23 g t r r y) * gup (g y) t a := by
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by
      rw [← mul_sum, gup_symm (g y) (h.2.2.1 y hy) a t, mul_comm]
  have hW : (∑ r, ∑ t, gup (g y) r t * chr23 g t r a y) =
      ∑ r, ∑ t, gup (g y) r t * chr23 g r t a y := by
    exact sum_congr rfl fun r _ => sum_congr rfl fun t _ => by
      rw [chr23_symm h.1 hy h.2.2.1 t r a]
  simp only [jf_pd_density h hy, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, hV, hW]
  ring

lemma jf_Bfd_contract (κ lam : ℝ) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Pt} (hκ : κ ≠ 0) (h : Fld 3 g U) {y : Pt} (hy : y ∈ U)
    (α ν σ : Fin 4) :
    κ * Bfd κ lam g α ν σ y = sqrtg g y *
      (1 / 2 * dl α σ * (∑ μ, gup (g y) μ ν * ∑ β, chr23 g μ β β y) +
        1 / 2 * gup (g y) α ν * (∑ β, chr23 g σ β β y) -
        (∑ μ, gup (g y) μ ν * chr23 g μ σ α y) -
        1 / 2 * dl ν σ * ((∑ ρ, gup (g y) ρ α * ∑ β, chr23 g ρ β β y) -
          ∑ ρ, ∑ τ, gup (g y) ρ τ * chr23 g ρ τ α y)) := by
  have hδ : (∑ μ, dl α μ * gup (g y) μ ν) = gup (g y) α ν := by
    simp [dl]
  have hgg : (∑ μ, g y μ σ * gup (g y) μ ν) = dl ν σ := by
    simp_rw [mul_comm (g y _ σ)]
    exact gup_g (g y) (h.2.2.2 y hy).ne ν σ
  calc
    _ = sqrtg g y * ∑ μ,
        (1 / 2 * ((∑ β, chr23 g μ β β y) * dl α σ +
          (∑ β, chr23 g σ β β y) * dl α μ) - chr23 g μ σ α y -
          1 / 2 * g y μ σ * ((∑ ρ, gup (g y) ρ α * ∑ β, chr23 g ρ β β y) -
            ∑ ρ, ∑ τ, gup (g y) ρ τ * chr23 g ρ τ α y)) * gup (g y) μ ν := by
      unfold Bfd
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun μ _ => ?_
      rw [jf_dFd_field κ lam hκ h hy]
      field_simp
    _ = sqrtg g y *
        (1 / 2 * dl α σ * (∑ μ, gup (g y) μ ν * ∑ β, chr23 g μ β β y) +
          1 / 2 * (∑ μ, dl α μ * gup (g y) μ ν) * (∑ β, chr23 g σ β β y) -
          (∑ μ, gup (g y) μ ν * chr23 g μ σ α y) -
          1 / 2 * (∑ μ, g y μ σ * gup (g y) μ ν) *
            ((∑ ρ, gup (g y) ρ α * ∑ β, chr23 g ρ β β y) -
              ∑ ρ, ∑ τ, gup (g y) ρ τ * chr23 g ρ τ α y)) := by
      arith_congr
      simp only [Fin.sum_univ_four]
      ring
    _ = _ := by rw [hδ, hgg]

lemma jf_Bfd_symm (κ lam : ℝ) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Pt} (hκ : κ ≠ 0) (h : Fld 3 g U) {y : Pt} (hy : y ∈ U)
    (α ν σ : Fin 4) :
    κ * (Bfd κ lam g α ν σ y + Bfd κ lam g ν α σ y) =
      pd (fun z => sqrtg g z * gup (g z) α ν) σ y -
        1 / 2 * dl ν σ * (∑ r, pd (fun z => sqrtg g z * gup (g z) r α) r y) -
        1 / 2 * dl α σ * (∑ r, pd (fun z => sqrtg g z * gup (g z) r ν) r y) := by
  rw [mul_add, jf_Bfd_contract κ lam hκ h hy, jf_Bfd_contract κ lam hκ h hy,
    jf_pd_density h hy, jf_div_density h hy, jf_div_density h hy]
  have hs := gup_symm (g y) (h.2.2.1 y hy)
  simp_rw [hs ν α, hs α, hs ν]
  ring

lemma jf_pd2_congr {f q : Pt → ℝ} {y : Pt} (he : f =ᶠ[𝓝 y] q) (a b : Fin 4) :
    pd2 f a b y = pd2 q a b y := by
  exact pd_eq_of_eventuallyEq
    (he.eventuallyEq_nhds.mono fun _ hz => pd_eq_of_eventuallyEq hz a) b

lemma jf_pd2_add {f q : Pt → ℝ} {U : Set Pt} {y : Pt}
    (hf : ContDiffOn ℝ 2 f U) (hq : ContDiffOn ℝ 2 q U)
    (hU : IsOpen U) (hy : y ∈ U) (a b : Fin 4) :
    pd2 (fun z => f z + q z) a b y = pd2 f a b y + pd2 q a b y := by
  change pd (pd (fun z => f z + q z) a) b y = _
  rw [pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy)
    (fun z hz => pd_add ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
      ((hq.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)) a)) b]
  exact pd_add (differentiableAt_pd (hf.contDiffAt (hU.mem_nhds hy)) a)
    (differentiableAt_pd (hq.contDiffAt (hU.mem_nhds hy)) a) b

lemma jf_pd2_sub {f q : Pt → ℝ} {U : Set Pt} {y : Pt}
    (hf : ContDiffOn ℝ 2 f U) (hq : ContDiffOn ℝ 2 q U)
    (hU : IsOpen U) (hy : y ∈ U) (a b : Fin 4) :
    pd2 (fun z => f z - q z) a b y = pd2 f a b y - pd2 q a b y := by
  change pd (pd (fun z => f z - q z) a) b y = _
  rw [pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy)
    (fun z hz => pd_sub ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
      ((hq.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)) a)) b]
  exact pd_sub (differentiableAt_pd (hf.contDiffAt (hU.mem_nhds hy)) a)
    (differentiableAt_pd (hq.contDiffAt (hU.mem_nhds hy)) a) b

lemma jf_pd2_const_mul {f : Pt → ℝ} {U : Set Pt} {y : Pt}
    (hf : ContDiffOn ℝ 2 f U) (hU : IsOpen U) (hy : y ∈ U)
    (r : ℝ) (a b : Fin 4) :
    pd2 (fun z => r * f z) a b y = r * pd2 f a b y := by
  change pd (pd (fun z => r * f z) a) b y = _
  rw [pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy)
    (fun z hz => pd_const_mul ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by norm_num)) r a)) b]
  exact pd_const_mul (differentiableAt_pd (hf.contDiffAt (hU.mem_nhds hy)) a) r b

lemma jf_pd2_sum {f : Fin 4 → Pt → ℝ} {U : Set Pt} {y : Pt}
    (hf : ∀ i, ContDiffOn ℝ 2 (f i) U) (hU : IsOpen U) (hy : y ∈ U)
    (a b : Fin 4) : pd2 (fun z => ∑ i, f i z) a b y = ∑ i, pd2 (f i) a b y := by
  change pd (pd (fun z => ∑ i, f i z) a) b y = _
  rw [pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy)
    (fun z hz => pd_sum (fun i => ((hf i).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by norm_num)) a)) b]
  exact pd_sum (fun i => differentiableAt_pd ((hf i).contDiffAt (hU.mem_nhds hy)) a) b

lemma jf_pd3_rotate {f : Pt → ℝ} {U : Set Pt} {y : Pt}
    (hf : ContDiffOn ℝ 3 f U) (hU : IsOpen U) (hy : y ∈ U) (a b c : Fin 4) :
    pd2 (pd f c) a b y = pd (fun z => pd2 f a b z) c y := by
  have h2 := hf.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  calc
    _ = pd2 (pd f a) c b y := by
      exact pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy)
        fun z hz => pd2_comm (h2.contDiffAt (hU.mem_nhds hz)) c a) b
    _ = pd2 (pd f a) b c y :=
      pd2_comm ((jf_contDiffOn_pd hf hU (by norm_num) a).contDiffAt (hU.mem_nhds hy)) c b
    _ = _ := rfl

lemma jf_double_div (κ : ℝ) (B H : Fin 4 → Fin 4 → Pt → ℝ) {U : Set Pt}
    (hκ : κ ≠ 0) (hU : IsOpen U)
    (hB : ∀ a b, ContDiffOn ℝ 2 (B a b) U)
    (hH : ∀ a b, ContDiffOn ℝ 3 (H a b) U) (σ : Fin 4)
    (he : ∀ z ∈ U, ∀ a b, κ * (B a b z + B b a z) =
      pd (H a b) σ z - 1 / 2 * dl b σ * (∑ r, pd (H r a) r z) -
        1 / 2 * dl a σ * (∑ r, pd (H r b) r z)) {y : Pt} (hy : y ∈ U) :
    ∑ b, ∑ a, pd2 (B a b) a b y = 0 := by
  have hP : ∀ a b c, ContDiffOn ℝ 2 (pd (H a b) c) U :=
    fun a b c => jf_contDiffOn_pd (hH a b) hU (by norm_num) c
  have hD : ∀ a, ContDiffOn ℝ 2 (fun z => ∑ r, pd (H r a) r z) U :=
    fun a => ContDiffOn.sum fun r _ => hP r a r
  have hd : ∀ a b, κ * (pd2 (B a b) a b y + pd2 (B b a) a b y) =
      pd2 (pd (H a b) σ) a b y -
        (1 / 2 * dl b σ) * (∑ r, pd2 (pd (H r a) r) a b y) -
        (1 / 2 * dl a σ) * (∑ r, pd2 (pd (H r b) r) a b y) := by
    intro a b
    have h := jf_pd2_congr (Filter.eventually_of_mem (hU.mem_nhds hy)
      fun z hz => he z hz a b) a b
    rw [jf_pd2_const_mul ((hB a b).add (hB b a)) hU hy,
      jf_pd2_add (hB a b) (hB b a) hU hy,
      jf_pd2_sub ((hP a b σ).sub (contDiffOn_const.mul (hD a)))
        (contDiffOn_const.mul (hD b)) hU hy,
      jf_pd2_sub (hP a b σ) (contDiffOn_const.mul (hD a)) hU hy,
      jf_pd2_const_mul (hD a) hU hy, jf_pd2_const_mul (hD b) hU hy,
      jf_pd2_sum (fun r => hP r a r) hU hy,
      jf_pd2_sum (fun r => hP r b r) hU hy] at h
    simpa only [mul_assoc] using h
  have hswap : (∑ b, ∑ a, pd2 (B b a) a b y) = ∑ b, ∑ a, pd2 (B a b) a b y := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
      pd2_comm ((hB a b).contDiffAt (hU.mem_nhds hy)) b a
  have hmain : (∑ b, ∑ a, pd2 (pd (H a b) σ) a b y) =
      ∑ b, ∑ a, pd (fun z => pd2 (H a b) a b z) σ y := by
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
      jf_pd3_rotate (hH a b) hU hy a b σ
  have hleft : (∑ b, ∑ a, (1 / 2 * dl b σ) *
      (∑ r, pd2 (pd (H r a) r) a b y)) =
      1 / 2 * ∑ b, ∑ a, pd (fun z => pd2 (H a b) a b z) σ y := by
    simp only [dl, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', mem_univ, ite_true,
      ← mul_sum]
    rfl
  have hright : (∑ b, ∑ a, (1 / 2 * dl a σ) *
      (∑ r, pd2 (pd (H r b) r) a b y)) =
      1 / 2 * ∑ b, ∑ a, pd (fun z => pd2 (H a b) a b z) σ y := by
    simp only [dl, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', mem_univ, ite_true, ← mul_sum]
    arith_congr
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
      pd2_comm ((hP a b a).contDiffAt (hU.mem_nhds hy)) σ b
  have hsum := congrArg (fun f : Fin 4 → Fin 4 → ℝ => ∑ b, ∑ a, f a b)
    (funext fun a => funext fun b => hd a b)
  simp only [sum_sub_distrib] at hsum
  rw [hmain, hleft, hright] at hsum
  simp only [← mul_sum, sum_add_distrib, hswap] at hsum
  have hz : κ * (2 * (∑ b, ∑ a, pd2 (B a b) a b y)) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hκ)).resolve_left (by norm_num)

/-- (17), p. 1115. -/
theorem eq17 : Eq17 := by
  intro κ lam g U y hκ h hy σ
  have hH : ∀ a b, ContDiffOn ℝ 3 (fun z => sqrtg g z * gup (g z) a b) U :=
    fun a b => (jf_contDiffOn_sqrtg h.2.1 h.2.2.2).mul
      (jf_contDiffOn_gup h.2.1 (fun z hz => (h.2.2.2 z hz).ne) a b)
  exact jf_double_div κ (fun a b => Bfd κ lam g a b σ)
    (fun a b z => sqrtg g z * gup (g z) a b) hκ h.1
    (fun a b => jf_contDiffOn_Bfd κ lam hκ h a b σ) hH σ
    (fun z hz a b => jf_Bfd_symm κ lam hκ h hz a b σ) hy

lemma jf_contDiff_pd {n m : WithTop ℕ∞} {f : Pt → ℝ}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (a : Fin 4) : ContDiff ℝ m (pd f a) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

lemma jf_tsupport_pd (f : Pt → ℝ) (a : Fin 4) : tsupport (pd f a) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (Pi.single a 1)

lemma jf_compact_pd {f : Pt → ℝ} (hf : HasCompactSupport f) (a : Fin 4) :
    HasCompactSupport (pd f a) :=
  hf.fderiv_apply (𝕜 := ℝ) (Pi.single a 1)

lemma jf_integrable_mul {f q : Pt → ℝ} {U : Set Pt}
    (hf : ContinuousOn f U) (hq : Continuous q) (hc : HasCompactSupport q)
    (hs : tsupport q ⊆ U) : Integrable (fun z => f z * q z) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right f q).trans (subset_tsupport q))).mp
  exact ((hf.mono hs).mul hq.continuousOn).integrableOn_compact hc

lemma jf_integral_pd2_mul {f q : Pt → ℝ} {U : Set Pt}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hq : ContDiff ℝ 2 q)
    (hc : HasCompactSupport q) (hs : tsupport q ⊆ U) (a b : Fin 4) :
    Integrable (fun z => f z * pd2 q a b z) ∧
      Integrable (fun z => pd2 f b a z * q z) ∧
      (∫ z, f z * pd2 q a b z) = ∫ z, pd2 f b a z * q z := by
  have hf' : ContDiffOn ℝ 1 (pd f b) U := jf_contDiffOn_pd hf hU (by norm_num) b
  have hf'' : ContinuousOn (pd2 f b a) U :=
    (jf_contDiffOn_pd hf' hU (m := 0) (by norm_num) a).continuousOn
  have hq' : ContDiff ℝ 1 (pd q a) := jf_contDiff_pd hq (by norm_num) a
  have hq'' : Continuous (pd2 q a b) :=
    (jf_contDiff_pd hq' (m := 0) (by norm_num) b).continuous
  have hc' := jf_compact_pd hc a
  have hs' := (jf_tsupport_pd q a).trans hs
  have hi₀ := jf_integrable_mul hf.continuousOn hq'.continuous hc' hs'
  have hi₁ := jf_integrable_mul hf.continuousOn hq'' (jf_compact_pd hc' b)
    ((jf_tsupport_pd (pd q a) b).trans hs')
  have hi₂ := jf_integrable_mul hf'.continuousOn hq'.continuous hc' hs'
  have hi₃ := jf_integrable_mul hf'.continuousOn hq.continuous hc hs
  have hi₄ := jf_integrable_mul hf'' hq.continuous hc hs
  have h₁ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := f) (g := pd q a) (v := Pi.single b 1) hi₂ hi₁ hi₀
    (fun z hz => (hf.contDiffAt (hU.mem_nhds (hs' hz))).differentiableAt (by norm_num))
    (fun z _ => hq'.differentiable (by norm_num) z)
  have h₂ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := pd f b) (g := q) (v := Pi.single a 1) hi₄ hi₂ hi₃
    (fun z hz => (hf'.contDiffAt (hU.mem_nhds (hs hz))).differentiableAt (by norm_num))
    (fun z _ => hq.differentiable (by norm_num) z)
  refine ⟨hi₁, hi₄, ?_⟩
  change (∫ z, f z * pd2 q a b z) = -(∫ z, pd f b z * pd q a z) at h₁
  change (∫ z, pd f b z * pd q a z) = -(∫ z, pd2 f b a z * q z) at h₂
  rw [h₁, h₂, neg_neg]

/-- (16), p. 1115. -/
theorem eq16 : Eq16 := by
  intro κ lam g U ξ hκ h hξ hc hs
  have hi := fun σ ν α => jf_integral_pd2_mul h.1
    (jf_contDiffOn_Bfd κ lam hκ h α ν σ) (hξ σ) (hc σ) (hs σ) ν α
  have ho : ∀ σ ν, Integrable (fun x => ∑ α, Bfd κ lam g α ν σ x * pd2 (ξ σ) ν α x) :=
    fun σ ν => integrable_finsetSum univ fun α _ => (hi σ ν α).1
  have hoσ : ∀ σ, Integrable (fun x => ∑ ν, ∑ α,
      Bfd κ lam g α ν σ x * pd2 (ξ σ) ν α x) :=
    fun σ => integrable_finsetSum univ fun ν _ => ho σ ν
  have ht : ∀ σ ν, Integrable (fun x => ∑ α, pd2 (Bfd κ lam g α ν σ) α ν x * ξ σ x) :=
    fun σ ν => integrable_finsetSum univ fun α _ => (hi σ ν α).2.1
  refine ⟨integrable_finsetSum univ (fun σ _ => hoσ σ), ?_⟩
  calc
    _ = ∑ σ, ∑ ν, ∑ α, ∫ x, Bfd κ lam g α ν σ x * pd2 (ξ σ) ν α x := by
      rw [integral_finsetSum univ (fun σ _ => hoσ σ)]
      refine sum_congr rfl fun σ _ => ?_
      rw [integral_finsetSum univ (fun ν _ => ho σ ν)]
      exact sum_congr rfl fun ν _ => integral_finsetSum univ (fun α _ => (hi σ ν α).1)
    _ = ∑ σ, ∫ x, ∑ ν, ∑ α, pd2 (Bfd κ lam g α ν σ) α ν x * ξ σ x := by
      refine sum_congr rfl fun σ _ => ?_
      rw [integral_finsetSum univ (fun ν _ => ht σ ν)]
      refine sum_congr rfl fun ν _ => ?_
      rw [integral_finsetSum univ (fun α _ => (hi σ ν α).2.1)]
      exact sum_congr rfl fun α _ => (hi σ ν α).2.2
    _ = 0 := by
      refine sum_eq_zero fun σ _ => ?_
      have hz : (fun x => ∑ ν, ∑ α, pd2 (Bfd κ lam g α ν σ) α ν x * ξ σ x) =
          fun _ => (0 : ℝ) := by
        funext x
        by_cases hx : x ∈ tsupport (ξ σ)
        · simp only [← sum_mul, eq17 κ lam g U x hκ h (hs σ hx) σ, zero_mul]
        · have hzero : ξ σ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
          simp only [hzero, mul_zero, sum_const_zero]
      rw [hz, integral_zero]

end PartF

/-! ## G: (18), the display before (22), (21) -/

section PartG

open Einstein1915.Nov4 (pd_eq_of_eventuallyEq pd_sum pd_mul pd_neg pd_add pd_sub pd_const_mul
  pd2_comm differentiableAt_pd)
open Einstein1916.Grundlage (gup_eq gup_symm g_gup)

lemma jg_Fld_mono {n k : WithTop ℕ∞} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hf : Fld n g U) (hkn : k ≤ n) : Fld k g U :=
  ⟨hf.1, fun μ ν => (hf.2.1 μ ν).of_le hkn, hf.2.2⟩

lemma jg_det_contDiffAt {n : WithTop ℕ∞} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Pt → Matrix ι ι ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ n (fun z => g z μ ν) y) :
    ContDiffAt ℝ n (fun z => (g z).det) y := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hg (σ i) i)

lemma jg_gup_contDiffAt {n : WithTop ℕ∞} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ n (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (μ ν : Fin 4) :
    ContDiffAt ℝ n (fun z => gup (g z) μ ν) y := by
  unfold gup Einstein1916.Grundlage.minor
  exact (contDiffAt_const.mul (jg_det_contDiffAt fun i j => hg (μ.succAbove i) (ν.succAbove j))).div
    (jg_det_contDiffAt hg) hd

lemma jg_pd_contDiffAt {n k : WithTop ℕ∞} {f : Pt → ℝ} {y : Pt}
    (hf : ContDiffAt ℝ n f y) (hkn : k + 1 ≤ n) (c : Fin 4) :
    ContDiffAt ℝ k (pd f c) y :=
  (hf.fderiv_right hkn).clm_apply contDiffAt_const

lemma jg_det_gup_neg {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.det < 0) : (gup g).det < 0 := by
  rw [gup_eq, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_lt_zero.mpr hg

lemma jg_gupd_symm {n : WithTop ℕ∞} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    {y : Pt} (hf : Fld n g U) (hy : y ∈ U) (c μ ν : Fin 4) :
    gupd g y c μ ν = gupd g y c ν μ := by
  exact pd_eq_of_eventuallyEq
    (Einstein1916.Grundlage.ev_gup_symm hf.1 hy hf.2.2.1 μ ν) c

lemma jg_dFd_field {κ lam : ℝ} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt}
    (hκ : κ ≠ 0) (hf : Fld 1 g U) (hy : y ∈ U) (μ ν α : Fin 4) :
    dFd (GsG κ lam) (gup (g y)) (gupd g y) μ ν α =
      sqrtg g y * (1 / (2 * κ) * ((∑ β, chr23 g μ β β y) * dl α ν + (∑ β, chr23 g ν β β y) * dl α μ)
        - 1 / κ * chr23 g μ ν α y
        - 1 / (2 * κ) * g y μ ν * ((∑ ρ, gup (g y) ρ α * ∑ β, chr23 g ρ β β y)
          - ∑ ρ, ∑ τ, gup (g y) ρ τ * chr23 g ρ τ α y)) := by
  rw [dFd_eq_dGg κ lam _ _ μ ν α hκ (jg_det_gup_neg (hf.2.2.2 y hy))
    (gup_symm _ (hf.2.2.1 y hy)) (jg_gupd_symm hf hy)]
  exact (eqJet23_field κ lam g U y hf.1 hy hf.2.1 hf.2.2.1 hf.2.2.2).2 μ ν α

lemma jg_dFd_contDiffAt {n k : WithTop ℕ∞} {κ lam : ℝ}
    {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt}
    (hκ : κ ≠ 0) (hf : Fld n g U) (hy : y ∈ U) (hkn : k + 1 ≤ n) (μ ν α : Fin 4) :
    ContDiffAt ℝ k (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν α) y := by
  have hle : k ≤ n := le_trans (le_add_of_nonneg_right (show (0 : WithTop ℕ∞) ≤ 1 from zero_le)) hkn
  have hg : ∀ μ ν, ContDiffAt ℝ n (fun z => g z μ ν) y :=
    fun μ ν => ((hf.2.1 μ ν) y hy).contDiffAt (hf.1.mem_nhds hy)
  have hgk := fun μ ν => (hg μ ν).of_le hle
  have hd := (hf.2.2.2 y hy).ne
  have hG := jg_gup_contDiffAt hgk hd
  have hpd := fun μ ν c => jg_pd_contDiffAt (hg μ ν) hkn c
  have hC : ∀ μ ν α, ContDiffAt ℝ k (chr23 g μ ν α) y := by
    intro μ ν α
    unfold chr23 Einstein1915.Nov4.br
    fun_prop
  have hS : ContDiffAt ℝ k (sqrtg g) y :=
    (jg_det_contDiffAt hgk).neg.sqrt (neg_ne_zero.mpr hd)
  have hf1 : Fld 1 g U := jg_Fld_mono hf
    (le_trans (le_add_of_nonneg_left (show (0 : WithTop ℕ∞) ≤ k from zero_le)) hkn)
  have hev := Filter.eventually_of_mem (hf.1.mem_nhds hy)
    (fun z hz => jg_dFd_field (lam := lam) hκ hf1 hz μ ν α)
  apply ContDiffAt.congr_of_eventuallyEq (f := fun z =>
    sqrtg g z * (1 / (2 * κ) * ((∑ β, chr23 g μ β β z) * dl α ν + (∑ β, chr23 g ν β β z) * dl α μ)
      - 1 / κ * chr23 g μ ν α z
      - 1 / (2 * κ) * g z μ ν * ((∑ ρ, gup (g z) ρ α * ∑ β, chr23 g ρ β β z)
        - ∑ ρ, ∑ τ, gup (g z) ρ τ * chr23 g ρ τ α z))) _ hev
  fun_prop

/-- (18) with (19) and (20), p. 1115. -/
theorem eq18 : Eq18 := by
  intro κ lam g U m y hκ hf hy
  have hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y :=
    fun μ ν => ((hf.2.1 μ ν) y hy).contDiffAt (hf.1.mem_nhds hy)
  have hd := (hf.2.2.2 y hy).ne
  have hG := fun μ ν => (jg_gup_contDiffAt hg hd μ ν).differentiableAt (by norm_num)
  have hF := fun μ ν α => (jg_dFd_contDiffAt (lam := lam) hκ hf hy (k := 1) (by norm_num) μ ν α).differentiableAt one_ne_zero
  have hdiv (ν σ : Fin 4) :
      ∑ α, pd (Bfd κ lam g α ν σ) α y =
        (∑ μ, (E7 κ lam g μ σ y + dFg (GsG κ lam) (gup (g y)) (gupd g y) μ σ) * gup (g y) μ ν)
        + ∑ μ, ∑ α, dFd (GsG κ lam) (gup (g y)) (gupd g y) μ σ α * gupd g y α μ ν := by
    calc
      _ = ∑ α, ∑ μ, (pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ σ α) α y * gup (g y) μ ν
          + dFd (GsG κ lam) (gup (g y)) (gupd g y) μ σ α * gupd g y α μ ν) := by
        apply sum_congr rfl; intro α _
        change pd (fun z => ∑ μ, dFd (GsG κ lam) (gup (g z)) (gupd g z) μ σ α * gup (g z) μ ν) α y = _
        erw [pd_sum (fun μ => (hF μ σ α).fun_mul (hG μ ν))]
        apply sum_congr rfl; intro μ _
        rw [pd_mul (hF μ σ α) (hG μ ν)]
        dsimp only [gupd]
        ring
      _ = _ := by
        rw [sum_comm]
        simp only [E7, sub_add_cancel, sum_add_distrib, sum_mul]
  have hdiv' (ν σ : Fin 4) :
      (∑ α, pd (Bfd κ lam g α ν σ) α y) + (T19 g m ν σ y + t20a κ lam g ν σ y)
        = ∑ μ, (E7 κ lam g μ σ y - m μ σ y) * gup (g y) μ ν := by
    rw [hdiv]
    unfold T19 t20a
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
    ring
  constructor
  · constructor
    · intro h ν σ
      have hh := hdiv' ν σ
      simp only [h, sub_self, zero_mul, sum_const_zero] at hh
      linarith
    · intro h μ σ
      have heq (ν : Fin 4) : ∑ ρ, (E7 κ lam g ρ σ y - m ρ σ y) * gup (g y) ρ ν = 0 := by
        rw [← hdiv', h]
        ring
      have hsum : ∑ ν, (∑ ρ, (E7 κ lam g ρ σ y - m ρ σ y) * gup (g y) ρ ν) * g y μ ν = 0 := by
        simp only [heq, zero_mul, sum_const_zero]
      have hinv : (∑ ν, (∑ ρ, (E7 κ lam g ρ σ y - m ρ σ y) * gup (g y) ρ ν) * g y μ ν)
          = E7 κ lam g μ σ y - m μ σ y := by
        calc
          _ = ∑ ρ, (E7 κ lam g ρ σ y - m ρ σ y) * (∑ ν, g y μ ν * gup (g y) ρ ν) := by
            simp only [sum_mul, mul_sum]
            rw [sum_comm]
            apply sum_congr rfl; intro ρ _
            apply sum_congr rfl; intro ν _
            ring
          _ = _ := by simp [g_gup _ hd]
      rw [hinv] at hsum
      linarith
  · intro ν σ
    have hS := (eq15.1 κ lam _ _ hκ (jg_det_gup_neg (hf.2.2.2 y hy))
      (gup_symm _ (hf.2.2.1 y hy)) (jg_gupd_symm hf hy)).2.2 ν σ
    unfold S14 at hS
    unfold t20a t20b
    linarith

lemma jg_fderiv_GsG {κ lam : ℝ} {G A : Matrix (Fin 4) (Fin 4) ℝ}
    {D B : Fin 4 → Fin 4 → Fin 4 → ℝ} (hG : G.det < 0)
    (hA : ∀ μ ν, A μ ν = A ν μ) (hB : ∀ c μ ν, B c μ ν = B c ν μ) :
    fderiv ℝ (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) =>
      GsG κ lam (Matrix.of p.1) p.2) (G, D) (A, B)
      = ∑ μ, ∑ ν, dFg (GsG κ lam) G D μ ν * A μ ν
        + ∑ c, ∑ μ, ∑ ν, dFd (GsG κ lam) G D μ ν c * B c μ ν := by
  have hL : HasDerivAt
      (fun ε : ℝ => ((fun μ ν => G μ ν + ε * A μ ν), fun c μ ν => D c μ ν + ε * B c μ ν))
      ((fun μ ν => A μ ν), fun c μ ν => B c μ ν) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).smul_const (fun μ ν => A μ ν)).const_add (fun μ ν => G μ ν)).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const (fun c μ ν => B c μ ν)).const_add (fun c μ ν => D c μ ν)) using 1 <;>
      first | rfl | simp only [one_smul]
  have h := (differentiableAt_GsG κ lam G D hG).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
  exact h.unique (hasDerivAt_GsG_line κ lam G A D B hG hA hB)

lemma jg_jet_differentiableAt {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) :
    DifferentiableAt ℝ (fun z => ((fun μ ν => gup (g z) μ ν), gupd g z)) y := by
  have hG := jg_gup_contDiffAt hg hd
  exact (differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun ν =>
    (hG μ ν).differentiableAt (by norm_num)).prodMk
    (differentiableAt_pi.2 fun c => differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun ν =>
      (jg_pd_contDiffAt (hG μ ν) (k := 1) (by norm_num) c).differentiableAt one_ne_zero)

lemma jg_pd_GsG {κ lam : ℝ} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt}
    (hf : Fld 2 g U) (hy : y ∈ U) (σ : Fin 4) :
    pd (fun z => GsG κ lam (gup (g z)) (gupd g z)) σ y =
      (∑ μ, ∑ ν, dFg (GsG κ lam) (gup (g y)) (gupd g y) μ ν * gupd g y σ μ ν)
      + ∑ c, ∑ μ, ∑ ν, dFd (GsG κ lam) (gup (g y)) (gupd g y) μ ν c
        * pd (fun z => gupd g z c μ ν) σ y := by
  have hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y :=
    fun μ ν => ((hf.2.1 μ ν) y hy).contDiffAt (hf.1.mem_nhds hy)
  have hd := (hf.2.2.2 y hy).ne
  have hG := fun μ ν => (jg_gup_contDiffAt hg hd μ ν).differentiableAt (by norm_num)
  have hD := fun c μ ν => (jg_pd_contDiffAt (jg_gup_contDiffAt hg hd μ ν)
    (k := 1) (by norm_num) c).differentiableAt one_ne_zero
  have hGp := differentiableAt_pi.2 fun μ => differentiableAt_pi.2 (hG μ)
  have hDp := differentiableAt_pi.2 fun c => differentiableAt_pi.2 fun μ => differentiableAt_pi.2 (hD c μ)
  have hdir : fderiv ℝ (fun z => ((fun μ ν => gup (g z) μ ν), gupd g z)) y (Pi.single σ 1)
      = ((fun μ ν => gupd g y σ μ ν), fun c μ ν => pd (fun z => gupd g z c μ ν) σ y) := by
    erw [hGp.fderiv_prodMk hDp, ContinuousLinearMap.prod_apply]
    arith_congr
    · ext μ ν
      erw [fderiv_pi (fun μ => differentiableAt_pi.2 (hG μ)), ContinuousLinearMap.pi_apply,
        fderiv_pi (hG μ), ContinuousLinearMap.pi_apply]
      rfl
    · funext c μ ν
      erw [fderiv_pi (fun c => differentiableAt_pi.2 fun μ => differentiableAt_pi.2 (hD c μ)),
        ContinuousLinearMap.pi_apply, fderiv_pi (fun μ => differentiableAt_pi.2 (hD c μ)),
        ContinuousLinearMap.pi_apply, fderiv_pi (hD c μ), ContinuousLinearMap.pi_apply]
      rfl
  have hB : ∀ c μ ν, pd (fun z => gupd g z c μ ν) σ y = pd (fun z => gupd g z c ν μ) σ y := by
    intro c μ ν
    exact pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hf.1.mem_nhds hy)
      (fun z hz => jg_gupd_symm hf hz c μ ν)) σ
  change fderiv ℝ ((fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) =>
    GsG κ lam (Matrix.of p.1) p.2) ∘ (fun z => ((fun μ ν => gup (g z) μ ν), gupd g z))) y (Pi.single σ 1) = _
  erw [fderiv_comp y (differentiableAt_GsG κ lam _ _ (jg_det_gup_neg (hf.2.2.2 y hy)))
    (jg_jet_differentiableAt hg hd), ContinuousLinearMap.comp_apply, hdir]
  exact jg_fderiv_GsG (jg_det_gup_neg (hf.2.2.2 y hy)) (jg_gupd_symm hf hy σ) hB

lemma jg_pd_double_sum {F : Fin 4 → Fin 4 → Pt → ℝ} {y : Pt}
    (hF : ∀ μ ν, DifferentiableAt ℝ (F μ ν) y) (c : Fin 4) :
    pd (fun z => ∑ μ, ∑ ν, F μ ν z) c y = ∑ μ, ∑ ν, pd (F μ ν) c y := by
  rw [pd_sum (fun μ => DifferentiableAt.fun_sum fun ν _ => hF μ ν)]
  exact sum_congr rfl fun μ _ => pd_sum (hF μ) c

/-- The display before (22), p. 1116. -/
theorem eq1116 : Eq1116 := by
  intro κ lam g U m hκ hf hsol y hy σ
  let F : Fin 4 → Fin 4 → Fin 4 → Pt → ℝ :=
    fun μ α ν z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ α ν
  let D : Fin 4 → Fin 4 → Fin 4 → Pt → ℝ := fun c μ α z => gupd g z c μ α
  let L : Pt → ℝ := fun z => GsG κ lam (gup (g z)) (gupd g z)
  have hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y :=
    fun μ ν => ((hf.2.1 μ ν) y hy).contDiffAt (hf.1.mem_nhds hy)
  have hd := (hf.2.2.2 y hy).ne
  have hG := jg_gup_contDiffAt hg hd
  have hF : ∀ μ α ν, DifferentiableAt ℝ (F μ α ν) y := fun μ α ν =>
    (jg_dFd_contDiffAt hκ hf hy (k := 1) (by norm_num) μ α ν).differentiableAt one_ne_zero
  have hD : ∀ c μ α, DifferentiableAt ℝ (D c μ α) y := fun c μ α =>
    (jg_pd_contDiffAt (hG μ α) (k := 1) (by norm_num) c).differentiableAt one_ne_zero
  have hL : DifferentiableAt ℝ L y := by
    change DifferentiableAt ℝ ((fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) =>
      GsG κ lam (Matrix.of p.1) p.2) ∘ (fun z => ((fun μ ν => gup (g z) μ ν), gupd g z))) y
    exact (differentiableAt_GsG κ lam (gup (g y)) (gupd g y)
      (jg_det_gup_neg (hf.2.2.2 y hy))).comp y (jg_jet_differentiableAt hg hd)
  have hchain : pd L σ y =
      (∑ μ, ∑ α, dFg (GsG κ lam) (gup (g y)) (gupd g y) μ α * D σ μ α y)
      + ∑ ν, ∑ μ, ∑ α, F μ α ν y * pd (D σ μ α) ν y := by
    rw [show pd L σ y = _ from jg_pd_GsG hf hy σ]
    arith_congr
    apply sum_congr rfl; intro ν _
    apply sum_congr rfl; intro μ _
    apply sum_congr rfl; intro α _
    exact congrArg (fun r => F μ α ν y * r) (pd2_comm (hG μ α) ν σ)
  have hS (ν : Fin 4) : DifferentiableAt ℝ (fun z => ∑ μ, ∑ α, F μ α ν z * D σ μ α z) y :=
    DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun α _ =>
      (hF μ α ν).fun_mul (hD σ μ α)
  have hprod (ν : Fin 4) :
      pd (fun z => ∑ μ, ∑ α, F μ α ν z * D σ μ α z) ν y =
        ∑ μ, ∑ α, (pd (F μ α ν) ν y * D σ μ α y + F μ α ν y * pd (D σ μ α) ν y) := by
    rw [jg_pd_double_sum (fun μ α => (hF μ α ν).fun_mul (hD σ μ α))]
    apply sum_congr rfl; intro μ _
    apply sum_congr rfl; intro α _
    rw [pd_mul (hF μ α ν) (hD σ μ α)]
    ring
  have hB (ν : Fin 4) : DifferentiableAt ℝ (t20b κ lam g ν σ) y := by
    change DifferentiableAt ℝ (fun z => 1 / 2 * (L z * dl ν σ - ∑ μ, ∑ α, F μ α ν z * D σ μ α z)) y
    exact ((hL.fun_mul (differentiableAt_const _)).fun_sub (hS ν)).const_mul _
  have hpdB (ν : Fin 4) : pd (t20b κ lam g ν σ) ν y =
      1 / 2 * (pd L ν y * dl ν σ
        - ∑ μ, ∑ α, (pd (F μ α ν) ν y * D σ μ α y + F μ α ν y * pd (D σ μ α) ν y)) := by
    change pd (fun z => 1 / 2 * (L z * dl ν σ - ∑ μ, ∑ α, F μ α ν z * D σ μ α z)) ν y = _
    rw [pd_const_mul ((hL.fun_mul (differentiableAt_const _)).fun_sub (hS ν)),
      pd_sub (hL.fun_mul (differentiableAt_const _)) (hS ν),
      pd_mul hL (differentiableAt_const _), Einstein1915.Nov4.pd_const, hprod]
    ring
  have heq (ν : Fin 4) : t20a κ lam g ν σ =ᶠ[𝓝 y] t20b κ lam g ν σ := by
    filter_upwards [hf.1.mem_nhds hy] with z hz
    exact (eq18 κ lam g U m z hκ hf hz).2 ν σ
  have hdelta : ∑ ν, pd L ν y * dl ν σ = pd L σ y := by simp [dl]
  have hmove : (∑ ν, ∑ μ, ∑ α, pd (F μ α ν) ν y * D σ μ α y)
      = ∑ μ, ∑ α, (∑ ν, pd (F μ α ν) ν y) * D σ μ α y := by
    simp only [sum_mul]
    exact Einstein1916.Grundlage.sum_rot3 _
  have hlin : (∑ ν, pd (t20b κ lam g ν σ) ν y) = 1 / 2 * (pd L σ y
      - (∑ μ, ∑ α, (∑ ν, pd (F μ α ν) ν y) * D σ μ α y)
      - ∑ ν, ∑ μ, ∑ α, F μ α ν y * pd (D σ μ α) ν y) := by
    simp_rw [hpdB]
    rw [← mul_sum]
    arith_congr
    simp only [sum_sub_distrib, sum_add_distrib]
    rw [hdelta, hmove]
    ring
  have heuler : (∑ μ, ∑ α, E7 κ lam g μ α y * D σ μ α y) =
      (∑ μ, ∑ α, (∑ ν, pd (F μ α ν) ν y) * D σ μ α y)
      - ∑ μ, ∑ α, dFg (GsG κ lam) (gup (g y)) (gupd g y) μ α * D σ μ α y := by
    simp only [E7, sub_mul, sum_sub_distrib, F]
  have hmain : (∑ ν, pd (t20b κ lam g ν σ) ν y) =
      -(1 / 2) * ∑ μ, ∑ α, E7 κ lam g μ α y * D σ μ α y := by
    rw [hlin, heuler, hchain]
    ring
  constructor
  · intro ν
    exact (hB ν).congr_of_eventuallyEq (heq ν)
  · have hswap : (∑ μ, ∑ α, E7 κ lam g μ α y * D σ μ α y) =
        ∑ μ, ∑ α, gupd g y σ μ α * m μ α y := by
      apply sum_congr rfl; intro μ _
      apply sum_congr rfl; intro α _
      rw [hsol y hy μ α]
      exact mul_comm _ _
    calc
      _ = (∑ ν, pd (t20b κ lam g ν σ) ν y) + 1 / 2 * ∑ μ, ∑ ν, gupd g y σ μ ν * m μ ν y := by
        arith_congr
        exact sum_congr rfl fun ν _ => pd_eq_of_eventuallyEq (heq ν) ν
      _ = 0 := by rw [hmain, hswap]; ring

/-- (21), p. 1115. -/
theorem eq21 : Eq21 := by
  intro κ lam g U m hκ hf hsol y hy σ
  have hf2 : Fld 2 g U := jg_Fld_mono hf (by norm_num)
  have hg : ∀ μ ν, ContDiffAt ℝ 3 (fun z => g z μ ν) y :=
    fun μ ν => ((hf.2.1 μ ν) y hy).contDiffAt (hf.1.mem_nhds hy)
  have hd := (hf.2.2.2 y hy).ne
  have hB (α ν : Fin 4) : ContDiffAt ℝ 2 (Bfd κ lam g α ν σ) y := by
    unfold Bfd
    exact ContDiffAt.sum fun μ _ =>
      (jg_dFd_contDiffAt hκ hf hy (by norm_num) μ σ α).mul
        ((jg_gup_contDiffAt hg hd μ ν).of_le (by norm_num))
  have heq (ν : Fin 4) : (fun z => T19 g m ν σ z + t20a κ lam g ν σ z) =ᶠ[𝓝 y]
      (fun z => -∑ α, pd (Bfd κ lam g α ν σ) α z) := by
    filter_upwards [hf.1.mem_nhds hy] with z hz
    have h := ((eq18 κ lam g U m z hκ hf2 hz).1.mp (hsol z hz)) ν σ
    linarith
  have hpdB (α ν : Fin 4) := differentiableAt_pd (hB α ν) α
  constructor
  · intro ν
    exact (DifferentiableAt.fun_sum (fun α _ => hpdB α ν)).neg.congr_of_eventuallyEq (heq ν)
  · calc
      _ = -∑ ν, ∑ α, pd2 (Bfd κ lam g α ν σ) α ν y := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl; intro ν _
        rw [pd_eq_of_eventuallyEq (heq ν), pd_neg, pd_sum (fun α => hpdB α ν)]
        rfl
      _ = 0 := by rw [eq17 κ lam g U y hκ hf hy σ, neg_zero]

end PartG

/-! ## H: the 1918 paper's use -/

section PartH

lemma jh_jet (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt)
    (hf : Fld 1 g U) (hy : y ∈ U) :
    (gup (g y)).det < 0 ∧ (∀ μ ν, gup (g y) μ ν = gup (g y) ν μ) ∧
      ∀ c μ ν, gupd g y c μ ν = gupd g y c ν μ := by
  refine ⟨?_, Einstein1916.Grundlage.gup_symm _ (hf.2.2.1 y hy), ?_⟩
  · rw [Einstein1916.Grundlage.det_gup, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_lt_zero'.mpr (hf.2.2.2 y hy)
  · intro c μ ν
    exact Einstein1915.Nov4.pd_eq_of_eventuallyEq (by
      filter_upwards [hf.1.mem_nhds hy] with z hz
      exact Einstein1916.Grundlage.gup_symm _ (hf.2.2.1 z hz) μ ν) c

lemma jh_Bfd (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt)
    (hκ : κ ≠ 0) (hf : Fld 1 g U) (hy : y ∈ U) (α ν σ : Fin 4) :
    Bfd κ lam g α ν σ y = S23 κ g α ν σ y := by
  obtain ⟨hn, hs, hD⟩ := jh_jet g U y hf hy
  simp only [Bfd, S23, dFd_eq_dGg κ lam _ _ _ _ _ hκ hn hs hD]

lemma jh_t20 (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt)
    (hκ : κ ≠ 0) (hf : Fld 1 g U) (hy : y ∈ U) (ν σ : Fin 4) :
    t20a κ lam g ν σ y = t20b κ lam g ν σ y := by
  obtain ⟨hn, hs, hD⟩ := jh_jet g U y hf hy
  have h := (eq15.1 κ lam _ _ hκ hn hs hD).2.2 ν σ
  simp only [S14] at h
  simp only [t20a, t20b]
  linarith

lemma jh_trace_dG19a (κ : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt)
    (hκ : κ ≠ 0) (hs : ∀ μ ν, gup (g y) μ ν = gup (g y) ν μ) (ν : Fin 4) :
    ∑ μ, ∑ α, Einstein1918.Energiesatz.dG19a κ g y μ α ν * gup (g y) μ α
      = 1 / κ * ((∑ ρ, gup (g y) ρ ν * ∑ β, chr23 g ρ β β y)
        - ∑ ρ, ∑ τ, gup (g y) ρ τ * chr23 g ρ τ ν y) := by
  fin_cases ν <;>
    simp [Einstein1918.Energiesatz.dG19a, dl, Fin.sum_univ_four] <;>
    simp only [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2] <;>
    field_simp <;> ring

lemma jh_t19 (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt)
    (hκ : κ ≠ 0) (hf : Fld 1 g U) (hy : y ∈ U) (ν σ : Fin 4) :
    t19 κ lam g ν σ y = t20b κ lam g ν σ y := by
  obtain ⟨hn, hs, hD⟩ := jh_jet g U y hf hy
  have hg : ∀ μ α, DifferentiableAt ℝ (fun z => g z μ α) y :=
    fun μ α => ((hf.2.1 μ α).contDiffAt (hf.1.mem_nhds hy)).differentiableAt one_ne_zero
  have hgu : ∀ μ α, DifferentiableAt ℝ (fun z => gup (g z) μ α) y := by
    intro μ α
    simp_rw [Einstein1916.Grundlage.gup_apply]
    exact Einstein1915.Nov4.differentiableAt_inv hg (hf.2.2.2 y hy).ne α μ
  let C := (∑ ρ, gup (g y) ρ ν * ∑ β, chr23 g ρ β β y)
    - ∑ ρ, ∑ τ, gup (g y) ρ τ * chr23 g ρ τ ν y
  have hfield := eqJet23_field κ lam g U y hf.1 hy hf.2.1 hf.2.2.1 hf.2.2.2
  have hFd : ∀ μ α, dFd (GsG κ lam) (gup (g y)) (gupd g y) μ α ν
      = sqrtg g y * (Einstein1918.Energiesatz.dG19a κ g y μ α ν
        - 1 / (2 * κ) * g y μ α * C) := by
    intro μ α
    rw [dFd_eq_dGg κ lam _ _ _ _ _ hκ hn hs hD, hfield.2]
    rfl
  have hgfd : ∀ μ α, Einstein1918.Energiesatz.gfd g σ y μ α
      = sqrtg g y * gupd g y σ μ α + gup (g y) μ α * pd (sqrtg g) σ y := by
    intro μ α
    exact Einstein1915.Nov4.pd_mul
      (Einstein1916.Grundlage.diff_sqrtg hg (hf.2.2.2 y hy)) (hgu μ α) σ
  have hpd : pd (sqrtg g) σ y
      = -(sqrtg g y / 2 * ∑ μ, ∑ α, g y μ α * gupd g y σ μ α) := by
    have ht := Einstein1916.Grundlage.g_dgup hg (hf.2.2.2 y hy).ne (Pi.single σ 1)
    have hp := Einstein1916.Grundlage.sqrtg_log_deriv hg (hf.2.2.2 y hy) σ
    have hsq : sqrtg g y ≠ 0 := (Einstein1916.Grundlage.sqrtg_pos (hf.2.2.2 y hy)).ne'
    change (∑ μ, ∑ α, g y μ α * gupd g y σ μ α)
      = -(∑ μ, ∑ α, gup (g y) μ α * pd (fun z => g z μ α) σ y) at ht
    have hp' := congrArg (fun a : ℝ => sqrtg g y * a) hp
    rw [← mul_assoc, mul_inv_cancel₀ hsq, one_mul] at hp'
    rw [ht, hp']
    ring
  have ht : ∑ μ, ∑ α, Einstein1918.Energiesatz.dG19a κ g y μ α ν * gup (g y) μ α
      = 1 / κ * C := jh_trace_dG19a κ g y hκ hs ν
  have hleft : ∑ μ, ∑ α, Einstein1918.Energiesatz.dG19a κ g y μ α ν * Einstein1918.Energiesatz.gfd g σ y μ α
      = sqrtg g y * (∑ μ, ∑ α, Einstein1918.Energiesatz.dG19a κ g y μ α ν * gupd g y σ μ α)
        + pd (sqrtg g) σ y * (∑ μ, ∑ α, Einstein1918.Energiesatz.dG19a κ g y μ α ν * gup (g y) μ α) := by
    simp only [hgfd, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by ring
  have hright : ∑ μ, ∑ α, dFd (GsG κ lam) (gup (g y)) (gupd g y) μ α ν * gupd g y σ μ α
      = sqrtg g y * (∑ μ, ∑ α, Einstein1918.Energiesatz.dG19a κ g y μ α ν * gupd g y σ μ α)
        - (sqrtg g y * (1 / (2 * κ)) * C) * (∑ μ, ∑ α, g y μ α * gupd g y σ μ α) := by
    simp only [hFd, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by ring
  simp only [t19, t20b, hfield.1, hleft, hright, ht, hpd]
  ring

lemma jh_Ucx (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt)
    (m : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) (hκ : κ ≠ 0) (hf : Fld 1 g U)
    (hy : y ∈ U) (ν σ : Fin 4) :
    Ucx κ lam g (T19 g m) ν σ y = T19 g m ν σ y + t20a κ lam g ν σ y := by
  rw [Ucx, add_assoc, ← Einstein1918.Energiesatz.t19_eq,
    jh_t19 κ lam g U y hκ hf hy, ← jh_t20 κ lam g U y hκ hf hy]

/-- The 1918 *Energiesatz*'s use of (19), (20), (21). -/
theorem eq1918 : Eq1918 := by
  constructor
  · intro κ lam g U m y hκ hf hy
    refine ⟨jh_Bfd κ lam g U y hκ hf hy, jh_t19 κ lam g U y hκ hf hy, ?_⟩
    intro ν σ
    rw [jh_Ucx κ lam g U m y hκ hf hy]
    simp only [T19, t20a, add_mul, Finset.sum_add_distrib]
    ring
  · intro κ lam g U m hκ hf he y hy ν σ
    have hf1 : Fld 1 g U :=
      ⟨hf.1, fun μ α => (hf.2.1 μ α).of_le (by norm_num), hf.2.2⟩
    have hf2 : Fld 2 g U :=
      ⟨hf.1, fun μ α => (hf.2.1 μ α).of_le (by norm_num), hf.2.2⟩
    have hb : ∀ α, S23 κ g α ν σ =ᶠ[𝓝 y] Bfd κ lam g α ν σ := by
      intro α
      filter_upwards [hf.1.mem_nhds hy] with z hz
      exact (jh_Bfd κ lam g U z hκ hf1 hz α ν σ).symm
    have hu : ∀ ν', Ucx κ lam g (T19 g m) ν' σ =ᶠ[𝓝 y]
        (fun z => T19 g m ν' σ z + t20a κ lam g ν' σ z) := by
      intro ν'
      filter_upwards [hf.1.mem_nhds hy] with z hz
      exact jh_Ucx κ lam g U m z hκ hf1 hz ν' σ
    have h18 := (eq18 κ lam g U m y hκ hf2 hy).1.mp (he y hy) ν σ
    have h21 := eq21 κ lam g U m hκ hf he y hy σ
    refine ⟨?_, fun ν' => (h21.1 ν').congr_of_eventuallyEq (hu ν'), ?_⟩
    · rw [Finset.sum_congr rfl (fun α _ => Einstein1915.Nov4.pd_eq_of_eventuallyEq (hb α) α),
        h18, jh_Ucx κ lam g U m y hκ hf1 hy]
    · rw [Finset.sum_congr rfl (fun ν' _ => Einstein1915.Nov4.pd_eq_of_eventuallyEq (hu ν') ν')]
      exact h21.2

end PartH

/-! ## K: (22) -/

section PartK

open Einstein1915.Nov4 (pd_add pd_const pd_eq_of_eventuallyEq)
open Einstein1918.Energiesatz (gPol boxP isOpen_boxP arr20 t19_eq t2_pol pd_prod01)

lemma jk_fld_of_le {k l : WithTop ℕ∞} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (h : Fld k g U) (hl : l ≤ k) : Fld l g U :=
  ⟨h.1, fun μ ν => (h.2.1 μ ν).of_le hl, h.2.2⟩

lemma jk_Tlow_T19 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 4 → Fin 4 → Pt → ℝ)
    (y : Pt) (hd : (g y).det ≠ 0) (μ ν : Fin 4) :
    Tlow g (T19 g m) μ ν y = -m ν μ y := by
  calc
    Tlow g (T19 g m) μ ν y =
        -∑ ρ, m ρ μ y * ∑ σ, g y ν σ * gup (g y) ρ σ := by
      simp only [Tlow, T19, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      arith_congr
      apply Finset.sum_congr rfl
      intro ρ _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = -m ν μ y := by
      simp [Einstein1916.Grundlage.g_gup _ hd, mul_ite]

lemma jk_contraction {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (h : Fld 3 g U) (m : Fin 4 → Fin 4 → Pt → ℝ) {y : Pt} (hy : y ∈ U) (σ : Fin 4) :
    (∑ μ, ∑ ν, gupd g y σ μ ν * Tlow g (T19 g m) μ ν y) =
      -(∑ μ, ∑ ν, gupd g y σ μ ν * m μ ν y) := by
  simp_rw [jk_Tlow_T19 g m y (h.2.2.2 y hy).ne, mul_neg, Finset.sum_neg_distrib]
  arith_congr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  rw [show gupd g y σ ν μ = gupd g y σ μ ν from
    pd_eq_of_eventuallyEq (Einstein1916.Grundlage.ev_gup_symm h.1 hy h.2.2.1 ν μ) σ]

lemma jk_div_T (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt)
    (m : Fin 4 → Fin 4 → Pt → ℝ) (hκ : κ ≠ 0) (hg : Fld 3 g U)
    (hm : ∀ z ∈ U, ∀ μ ν, E7 κ lam g μ ν z = m μ ν z) (y : Pt) (hy : y ∈ U) (σ : Fin 4) :
    (∀ ν, DifferentiableAt ℝ (T19 g m ν σ) y) ∧
      (∑ ν, pd (T19 g m ν σ) ν y) = -∑ ν, pd (t20a κ lam g ν σ) ν y := by
  have ht := eq1116 κ lam g U m hκ (jk_fld_of_le hg (by norm_num)) hm y hy σ
  have htotal := eq21 κ lam g U m hκ hg hm y hy σ
  have hT : ∀ ν, DifferentiableAt ℝ (T19 g m ν σ) y := by
    intro ν
    simpa only [Pi.sub_def, add_sub_cancel_right] using (htotal.1 ν).sub (ht.1 ν)
  refine ⟨hT, ?_⟩
  have hsum := htotal.2
  simp_rw [pd_add (hT _) (ht.1 _)] at hsum
  rw [Finset.sum_add_distrib] at hsum
  linarith

lemma jk_eq22_general (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt)
    (m : Fin 4 → Fin 4 → Pt → ℝ) (hκ : κ ≠ 0) (hg : Fld 3 g U)
    (hm : ∀ z ∈ U, ∀ μ ν, E7 κ lam g μ ν z = m μ ν z) (y : Pt) (hy : y ∈ U) (σ : Fin 4) :
    (∀ ν, DifferentiableAt ℝ (T19 g m ν σ) y) ∧
      (∑ ν, pd (T19 g m ν σ) ν y) +
        1 / 2 * ∑ μ, ∑ ν, gupd g y σ μ ν * Tlow g (T19 g m) μ ν y = 0 ∧
      ((∑ ν, pd (T19 g m ν σ) ν y) -
          1 / 2 * ∑ μ, ∑ ν, gupd g y σ μ ν * Tlow g (T19 g m) μ ν y = 0 ↔
        ∑ μ, ∑ ν, gupd g y σ μ ν * Tlow g (T19 g m) μ ν y = 0) := by
  have hT := jk_div_T κ lam g U m hκ hg hm y hy σ
  have ht := (eq1116 κ lam g U m hκ (jk_fld_of_le hg (by norm_num)) hm y hy σ).2
  have hc := jk_contraction hg m hy σ
  have hp : (∑ ν, pd (T19 g m ν σ) ν y) +
      1 / 2 * ∑ μ, ∑ ν, gupd g y σ μ ν * Tlow g (T19 g m) μ ν y = 0 := by
    linarith [hT.2]
  refine ⟨hT.1, hp, ?_⟩
  constructor <;> intro hz <;> linarith

lemma jk_fld_pol : Fld 3 (gPol 1) boxP := by
  refine ⟨isOpen_boxP, ?_, ?_, ?_⟩
  · intro μ ν
    apply ContDiff.contDiffOn
    rw [Einstein1918.Energiesatz.gPol_eq]
    by_cases h : μ = ν
    · subst ν
      simp only [Matrix.diagonal_apply_eq]
      fin_cases μ <;> simp [Einstein1918.Energiesatz.dP] <;> fun_prop
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact contDiff_const
  · intro z _ μ ν
    exact Einstein1918.Energiesatz.diag_symm _ μ ν
  · intro z hz
    exact Einstein1918.Energiesatz.det_gPol (by norm_num) hz

lemma jk_t20a_pol {z : Pt} (hz : z ∈ boxP) (ν σ : Fin 4) :
    t20a 1 0 (gPol 1) ν σ z = arr20 z σ ν := by
  rw [(eq18 1 0 (gPol 1) boxP (E7 1 0 (gPol 1)) z one_ne_zero
      (jk_fld_of_le jk_fld_pol (by norm_num)) hz).2 ν σ,
    ← (eq1918.1 1 0 (gPol 1) boxP (E7 1 0 (gPol 1)) z one_ne_zero
      (jk_fld_of_le jk_fld_pol (by norm_num)) hz).2.1 ν σ,
    t19_eq]
  simpa [t1, Einstein1918.Energiesatz.GstarL] using
    (t2_pol (κ := 1) (R := 1) (by norm_num) one_ne_zero hz σ ν)

set_option maxHeartbeats 1000000 in
lemma jk_div_t20a_pol {x : Pt} (hx : x ∈ boxP) :
    (∑ ν, pd (t20a 1 0 (gPol 1) ν 0) ν x) =
      -(2 * Real.sin (x 0) * Real.cos (x 0) * Real.sin (x 1)) := by
  have hp (ν : Fin 4) : pd (t20a 1 0 (gPol 1) ν 0) ν x = pd (fun z => arr20 z 0 ν) ν x :=
    pd_eq_of_eventuallyEq (Filter.eventually_of_mem (isOpen_boxP.mem_nhds hx)
      fun z hz => jk_t20a_pol hz ν 0) ν
  simp_rw [hp]
  simp only [Fin.sum_univ_four]
  change pd (fun z => Real.cos (z 0) ^ 2 * Real.sin (z 1)) 0 x +
    pd (fun _ => 0) 1 x + pd (fun _ => 0) 2 x + pd (fun _ => 0) 3 x = _
  rw [pd_prod01 (Einstein1918.Energiesatz.hasDerivAt_cos_sq (x 0))
    (Real.hasDerivAt_sin (x 1))]
  simp only [pd_const, Fin.reduceEq, ite_true, ite_false, add_zero]
  ring

/-- (22), p. 1116, false as printed. -/
theorem eq22 : Eq22 := by
  refine ⟨jk_eq22_general, ?_⟩
  let y : Pt := ![Real.pi / 4, Real.pi / 2, 0, 0]
  have hy : y ∈ boxP := by
    change 0 < Real.pi / 4 ∧ Real.pi / 4 < Real.pi ∧
      0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
    have hp := Real.pi_pos
    constructor
    · positivity
    constructor
    · linarith
    constructor
    · positivity
    · linarith
  refine ⟨gPol 1, boxP, y, 0, jk_fld_pol, hy, ?_⟩
  have ht : (∑ ν, pd (t20a 1 0 (gPol 1) ν 0) ν y) = -1 := by
    rw [jk_div_t20a_pol hy]
    dsimp [y]
    rw [Real.sin_pi_div_two, mul_one, ← Real.sin_two_mul,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hT := jk_div_T 1 0 (gPol 1) boxP (E7 1 0 (gPol 1)) one_ne_zero jk_fld_pol
    (fun _ _ _ _ => rfl) y hy 0
  have hp := jk_eq22_general 1 0 (gPol 1) boxP (E7 1 0 (gPol 1)) one_ne_zero jk_fld_pol
    (fun _ _ _ _ => rfl) y hy 0
  intro hz
  linarith [hT.2, hp.2.1]

end PartK

/-! ## R: (3) on a box under the page's boundary condition -/

section PartR

open Einstein1915.Nov4 (Pt pd pd2)

lemma jr_integral_divergence_box_eq_zero (V : Fin 4 → Pt → ℝ) (lo hi : Pt)
    (hle : lo ≤ hi) (hV : ∀ i, ContDiff ℝ 1 (V i))
    (hbd : ∀ z ∈ Set.Icc lo hi, (∃ i, z i = lo i ∨ z i = hi i) → ∀ i, V i z = 0) :
    (∫ x in Set.Icc lo hi, ∑ i, pd (V i) i x) = 0 := by
  have hint : IntegrableOn (fun x => ∑ i, pd (V i) i x) (Set.Icc lo hi) :=
    integrable_finsetSum _ fun i _ =>
      ja_integrableOn_pd (hV i) i isCompact_Icc.isBounded
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' lo hi hle V
    (fun i x => fderiv ℝ (V i) x) ∅ Set.countable_empty
    (fun i => (hV i).continuous.continuousOn)
    (fun x _ i => ((hV i).differentiable one_ne_zero x).hasFDerivAt) hint
  change (∫ x in Set.Icc lo hi, ∑ i, pd (V i) i x) = _ at hdiv
  rw [hdiv]
  refine sum_eq_zero fun i _ => ?_
  have hface (c : ℝ) (hc : c ∈ Set.Icc (lo i) (hi i)) (hce : c = lo i ∨ c = hi i) :
      (∫ x in Set.Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove),
        V i (i.insertNth c x)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact hbd _ (Fin.insertNth_mem_Icc.mpr ⟨hc, hx⟩)
      ⟨i, by simpa only [Fin.insertNth_apply_same] using hce⟩ i
  rw [hface (hi i) ⟨hle i, le_rfl⟩ (Or.inr rfl),
    hface (lo i) ⟨le_rfl, hle i⟩ (Or.inl rfl), sub_self]

/-- A complement to `Eq2` (B), whose variations have compact support inside the region: (3) for variations that vanish,
with their first derivatives, on the boundary of a box, the page's condition (p. 1112: "daß an den Integrationsgrenzen
die δq_(ϱ), δg^{μν} und ∂δg_μν/∂x_σ alle verschwinden"; where δg^{μν} = 0, the derivatives of the lower δg_μν vanish
exactly when those of δg^{μν} do). For a C² field of the g^{μν} and a C² variation h with h = 0 and fderiv h = 0 at
every point of the box's boundary, ∫ over the box of 𝔥 − 𝔥* (the part of `Eq2`) is integrable and the same for the field
g^{μν} + εh as for g^{μν}, for every ε. -/
theorem eq2_box (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (Gu h : Pt → Fin 4 → Fin 4 → ℝ)
    (lo hi : Pt) (ha : ContDiff ℝ 1 a) (hGu : ContDiff ℝ 2 Gu) (hh : ContDiff ℝ 2 h) (hle : lo ≤ hi)
    (hbd : ∀ z ∈ Set.Icc lo hi, (∃ i, z i = lo i ∨ z i = hi i) → h z = 0 ∧ fderiv ℝ h z = 0) (ε : ℝ) :
    IntegrableOn (fun x => h2nd a (Gu + ε • h) x - h1st a ((Gu + ε • h) x) (jet1 (Gu + ε • h) x))
        (Set.Icc lo hi) ∧
      ∫ x in Set.Icc lo hi, (h2nd a (Gu + ε • h) x - h1st a ((Gu + ε • h) x) (jet1 (Gu + ε • h) x))
        = ∫ x in Set.Icc lo hi, (h2nd a Gu x - h1st a (Gu x) (jet1 Gu x)) := by
  classical
  have hGuε : ContDiff ℝ 2 (Gu + ε • h) := hGu.add (hh.const_smul ε)
  have hW := ja_contDiff_Wdiv ha hGu
  have hWε := ja_contDiff_Wdiv ha hGuε
  let V : Fin 4 → Pt → ℝ := fun σ => Wdiv a (Gu + ε • h) σ - Wdiv a Gu σ
  have hV (σ : Fin 4) : ContDiff ℝ 1 (V σ) := (hWε σ).sub (hW σ)
  have hVbd : ∀ z ∈ Set.Icc lo hi, (∃ i, z i = lo i ∨ z i = hi i) → ∀ σ, V σ z = 0 := by
    intro z hz hb σ
    obtain ⟨hhz, hdhz⟩ := hbd z hz hb
    have hval : (Gu + ε • h) z = Gu z := by
      change Gu z + ε • h z = Gu z
      rw [hhz, smul_zero, add_zero]
    have hderiv : fderiv ℝ (Gu + ε • h) z = fderiv ℝ Gu z := by
      change fderiv ℝ (fun y => Gu y + ε • h y) z = fderiv ℝ Gu z
      rw [fderiv_fun_add (hGu.differentiable two_ne_zero z)
        ((hh.const_smul ε).differentiable two_ne_zero z),
        fderiv_fun_const_smul (hh.differentiable two_ne_zero z) ε,
        hdhz, smul_zero, add_zero]
    have hjet (τ : Fin 4) : jet1 (Gu + ε • h) z τ = jet1 Gu z τ := by
      rw [← ja_fderiv_jet1 hGuε, ← ja_fderiv_jet1 hGu, hderiv]
    apply sub_eq_zero.mpr
    change (∑ τ, ∑ μ, ∑ ν, a ((Gu + ε • h) z) σ τ μ ν * jet1 (Gu + ε • h) z τ μ ν) =
      ∑ τ, ∑ μ, ∑ ν, a (Gu z) σ τ μ ν * jet1 Gu z τ μ ν
    simp only [hval, hjet]
  have hiW : ∀ σ, IntegrableOn (pd (Wdiv a Gu σ) σ) (Set.Icc lo hi) :=
    fun σ => ja_integrableOn_pd (hW σ) σ isCompact_Icc.isBounded
  have hiε : ∀ σ, IntegrableOn (pd (Wdiv a (Gu + ε • h) σ) σ) (Set.Icc lo hi) :=
    fun σ => ja_integrableOn_pd (hWε σ) σ isCompact_Icc.isBounded
  have hsplit : ∀ (G : Pt → Fin 4 → Fin 4 → ℝ), ContDiff ℝ 2 G →
      (fun x => h2nd a G x - h1st a (G x) (jet1 G x)) =
        fun x => ∑ σ, pd (Wdiv a G σ) σ x := by
    intro G hG
    funext x
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using eq2.1 a G x ha hG)
  rw [hsplit _ hGuε, hsplit _ hGu]
  refine ⟨integrable_finsetSum _ (fun σ _ => hiε σ), ?_⟩
  have hzero := jr_integral_divergence_box_eq_zero V lo hi hle hV hVbd
  have hpd (x : Pt) (σ : Fin 4) : pd (V σ) σ x =
      pd (Wdiv a (Gu + ε • h) σ) σ x - pd (Wdiv a Gu σ) σ x :=
    Einstein1915.Nov4.pd_sub ((hWε σ).differentiable one_ne_zero x)
      ((hW σ).differentiable one_ne_zero x) σ
  simp_rw [hpd, sum_sub_distrib] at hzero
  rw [integral_sub (integrable_finsetSum _ (fun σ _ => hiε σ))
    (integrable_finsetSum _ (fun σ _ => hiW σ))] at hzero
  exact sub_eq_zero.mp hzero

end PartR

end Einstein1916.Hamilton
