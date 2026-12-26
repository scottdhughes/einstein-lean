import EinsteinFormal.Hamilton1916.Statements51e
import EinsteinFormal.Hamilton1916.Region51e
import EinsteinFormal.Hamilton1916.Second51e

/-!
# Proofs: the variational principle with second derivatives (1916 *Hamilton*), leg 51e

Proves `EqHamiltonSecond` and `EqHamiltonCurvature` of `Statements51e`.

Outline:
1. `Boundary51e`: `∫_Ω ∂V/∂x_c dτ = 0` for `V` C¹ near the closure of a bounded open `Ω` and zero on its boundary.
2. `Region51e`: the first variation of `∫_Ω ℌ* dτ` for the variations of p. 1112, and (1a) ⟺ (4), (5).
3. (2) at every point of `Ω` for the varied fields (`Second51e`): `ℌ = ℌ* + Σ ∂W^σ/∂x_σ`. On the boundary `W` contains only
   `g^{μν}` and `g^{μν}_σ`, which are not varied there; so `F` does not depend on `ε`, and (3) follows.
4. For `𝔊` the identity is footnote 2 of p. 1113 (`eqFn1113`), used for the varied metric `gvar`.
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology Set
open Einstein1915.Nov4 (Pt pd pd2 pd_mul pd_add pd_const_mul pd_eq_of_eventuallyEq differentiableAt_pd)
open Einstein1916.Grundlage (gup sqrtg chr23 gup_eq gup_apply gup_symm contDiffAt_inv4 contDiffAt_chr23 chr23_eq_chr)
open Einstein1918.Energiesatz (gupd GsG chrG Pbr)

section Varied

variable {m : ℕ} {g h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {q η : Pt → Fin m → ℝ} {U Ω : Set Pt}

/-- The varied `g^{μν}` as a field. -/
private noncomputable def Gv (g h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (z : Pt) : Fin 4 → Fin 4 → ℝ :=
  fun μ ν => (gup (g z) + ε • h z) μ ν

private lemma gup_at (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) (μ ν : Fin 4) :
    ContDiffAt ℝ 2 (fun z => gup (g z) μ ν) x :=
  jg_gup_contDiffAt (fun a b => (hg.2.1 a b x hx).contDiffAt (hg.1.mem_nhds hx)) (hg.2.2.2 x hx).ne μ ν

private lemma Gv_entry (hg : Fld 2 g U) (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) (ε : ℝ) {x : Pt} (hx : x ∈ U)
    (μ ν : Fin 4) : ContDiffAt ℝ 2 (fun z => (gup (g z) + ε • h z) μ ν) x :=
  (gup_at hg hx μ ν).add (contDiffAt_const.mul (hh μ ν).contDiffAt)

private lemma Gv_at (hg : Fld 2 g U) (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) (ε : ℝ) {x : Pt} (hx : x ∈ U) :
    ContDiffAt ℝ 2 (Gv g h ε) x :=
  contDiffAt_pi.mpr fun μ => contDiffAt_pi.mpr fun ν => Gv_entry hg hh ε hx μ ν

private lemma pd_Gv (hg : Fld 2 g U) (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) (ε : ℝ) {x : Pt} (hx : x ∈ U)
    (c μ ν : Fin 4) : pd (fun z => (gup (g z) + ε • h z) μ ν) c x = (gupd g x + ε • jetU h x) c μ ν := by
  have h1 : DifferentiableAt ℝ (fun z => gup (g z) μ ν) x := (gup_at hg hx μ ν).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun z => h z μ ν) x := (hh μ ν).differentiable (by norm_num) x
  change pd (fun z => gup (g z) μ ν + ε * h z μ ν) c x = _
  rw [pd_add h1 (h2.const_mul ε), pd_const_mul h2]
  rfl

private lemma jet1_Gv (hg : Fld 2 g U) (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) (ε : ℝ) {x : Pt} (hx : x ∈ U) :
    jet1 (Gv g h ε) x = gupd g x + ε • jetU h x := by
  funext c μ ν; exact pd_Gv hg hh ε hx c μ ν

private lemma pd2_Gv (hg : Fld 2 g U) (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) (ε : ℝ) {x : Pt} (hx : x ∈ U)
    (σ τ μ ν : Fin 4) : pd2 (fun z => Gv g h ε z μ ν) σ τ x =
      (jetUU (fun z => gup (g z)) x + ε • jetUU h x) σ τ μ ν := by
  have he : pd (fun z => Gv g h ε z μ ν) σ =ᶠ[𝓝 x] fun z => pd (fun z => gup (g z) μ ν) σ z + ε * pd (fun z => h z μ ν) σ z := by
    filter_upwards [hg.1.mem_nhds hx] with z hz
    exact pd_Gv hg hh ε hz σ μ ν
  have h1 := differentiableAt_pd (gup_at hg hx μ ν) σ
  have h2 := differentiableAt_pd (hh μ ν).contDiffAt (x := x) σ
  rw [pd2, pd_eq_of_eventuallyEq he τ, pd_add h1 (h2.const_mul ε), pd_const_mul h2]
  rfl

/-- (2) at a point for the varied field. -/
private lemma Hlin_split {a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hg : Fld 2 g U)
    (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) (ε : ℝ) {x : Pt} (hx : x ∈ U) (ha : ContDiffAt ℝ 1 a (Gv g h ε x))
    (R : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (q' : Fin m → ℝ) (dq' : Fin 4 → Fin m → ℝ) :
    Hlin a R (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (jetUU (fun z => gup (g z)) x + ε • jetUU h x) q' dq' =
      Hstar a R (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) q' dq' + ∑ σ, pd (Wdiv a (Gv g h ε) σ) σ x := by
  have he := eq2_at ha (Gv_at hg hh ε hx)
  rw [jet1_Gv hg hh ε hx] at he
  have h2 : h2nd a (Gv g h ε) x = ∑ σ, ∑ τ, ∑ μ, ∑ ν, a (gup (g x) + ε • h x) σ τ μ ν *
      (jetUU (fun z => gup (g z)) x + ε • jetUU h x) σ τ μ ν :=
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => by rw [pd2_Gv hg hh ε hx]; rfl
  have h1 : h1st a (Gv g h ε x) (gupd g x + ε • jetU h x) = h1st a (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) := rfl
  rw [Hlin, Hstar, ← h2, he, h1, add_right_comm]

/-- `W^σ` contains only the `g^{μν}` and the `g^{μν}_σ`. -/
private lemma Wdiv_congr {a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {G G' : Pt → Fin 4 → Fin 4 → ℝ}
    {x : Pt} (h0 : G x = G' x) (h1 : jet1 G x = jet1 G' x) (σ : Fin 4) : Wdiv a G σ x = Wdiv a G' σ x := by
  have h : ∀ G : Pt → Fin 4 → Fin 4 → ℝ, Wdiv a G σ x = ∑ τ, ∑ μ, ∑ ν, a (G x) σ τ μ ν * jet1 G x τ μ ν := fun _ => rfl
  rw [h, h, h0, h1]

end Varied

/-! ## (1), (2), (3), (1a) -/

set_option maxHeartbeats 800000 in
/-- (1)–(5), pp. 1111–1112. -/
theorem eqHamiltonSecond : EqHamiltonSecond := by
  intro m a R A O g q U Ω hA ha hO hR hg hq hjA hjO hΩ hb hΩU
  have hO' : IsOpen ({p : JetH m | p.1 ∈ A} ∩ O) := (hA.preimage continuous_fst).inter hO
  have hH := Hstar_contDiffOn hA ha hR
  have hj : ∀ x ∈ U, jetH g q x ∈ ({p : JetH m | p.1 ∈ A} ∩ O) := fun x hx => ⟨hjA x hx, hjO x hx⟩
  have h2 : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      ∀ᶠ ε in 𝓝 (0 : ℝ),
        IntegrableOn (fun x => Hlin a R (gup (g x) + ε • h x) (gupd g x + ε • jetU h x)
          (jetUU (fun z => gup (g z)) x + ε • jetUU h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)) Ω ∧
        IntegrableOn (fun x => Hstar a R (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (q x + ε • η x)
          (jetQ q x + ε • jetQ η x)) Ω ∧
        action2 (Hlin a R) g q h η Ω ε = action1 (Hstar a R) g q h η Ω ε
          + ∫ x in Ω, ∑ σ, pd (Wdiv a (fun z μ ν => gup (g z) μ ν) σ) σ x := by
    intro h η hv
    obtain ⟨δ, hδ, W, hW, hKW, hWU, hmem⟩ := tubeH hO' hg hq hj hb hΩU hv
    have hC : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ W, ContDiffAt ℝ 1 a (Gv g h ε x) := fun ε hε x hx =>
      ((ha _ (hmem ε hε x hx).1).contDiffAt (hA.mem_nhds (hmem ε hε x hx).1)).of_le (by norm_num)
    have hWd : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ σ, ∀ x ∈ W, ContDiffAt ℝ 1 (Wdiv a (Gv g h ε) σ) x := fun ε hε σ x hx =>
      Wdiv_contDiffAt (hC ε hε x hx) (Gv_at hg hv.1 ε (hWU hx)) σ
    have h0δ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
    have hG0 : Gv g h 0 = fun z μ ν => gup (g z) μ ν := by funext z μ ν; simp [Gv]
    filter_upwards [Metric.ball_mem_nhds 0 hδ, (region1 hO' hH hg hq hj hΩ hb hΩU hv).1] with ε hε hi1
    have hpt : ∀ x ∈ Ω, Hlin a R (gup (g x) + ε • h x) (gupd g x + ε • jetU h x)
        (jetUU (fun z => gup (g z)) x + ε • jetUU h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x) =
        Hstar a R (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)
          + ∑ σ, pd (Wdiv a (Gv g h ε) σ) σ x := by
      intro x hx
      exact Hlin_split hg hv.1 ε (hΩU (subset_closure hx)) (hC ε hε x (hKW (subset_closure hx))) R _ _
    have hiW : IntegrableOn (fun x => ∑ σ, pd (Wdiv a (Gv g h ε) σ) σ x) Ω :=
      integrable_finsetSum _ fun σ _ => intOn hb fun x hx => contAt_pd (hWd ε hε σ x (hKW hx)) σ
    refine ⟨(hi1.add hiW).congr_fun (fun x hx => (hpt x hx).symm) hΩ.measurableSet, hi1, ?_⟩
    rw [action2, action1, setIntegral_congr_fun hΩ.measurableSet hpt, integral_add hi1 hiW, ← hG0]
    refine congrArg (fun t : ℝ => _ + t) (flux_eq hW (hWd ε hε) (hWd 0 h0δ) hΩ hb hKW fun σ x hx => ?_)
    have hxU := hΩU (frontier_subset_closure hx)
    obtain ⟨e1, e2, -⟩ := hv.2.2.2 x hx
    have hj1 : jet1 (Gv g h ε) x = jet1 (Gv g h 0) x := by
      rw [jet1_Gv hg hv.1 ε hxU, jet1_Gv hg hv.1 0 hxU, e2, smul_zero, smul_zero]
    have hv1 : Gv g h ε x = Gv g h 0 x := by
      funext μ ν; simp [Gv, e1]
    exact Wdiv_congr hv1 hj1 σ
  have h3 : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      HasDerivAt (action2 (Hlin a R) g q h η Ω)
        (-∫ x in Ω, (∑ μ, ∑ ν, E4 (Hstar a R) g q μ ν x * h x μ ν + ∑ i, E5 (Hstar a R) g q i x * η x i)) 0 ∧
      HasDerivAt (action1 (Hstar a R) g q h η Ω)
        (-∫ x in Ω, (∑ μ, ∑ ν, E4 (Hstar a R) g q μ ν x * h x μ ν + ∑ i, E5 (Hstar a R) g q i x * η x i)) 0 := by
    intro h η hv
    have h1 := (region1 hO' hH hg hq hj hΩ hb hΩU hv).2
    exact ⟨(h1.add_const _).congr_of_eventuallyEq ((h2 h η hv).mono fun ε hε => hε.2.2), h1⟩
  have h4 : (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
        deriv (action2 (Hlin a R) g q h η Ω) 0 = 0) ↔
      ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
        deriv (action1 (Hstar a R) g q h η Ω) 0 = 0 :=
    forall₃_congr fun h η hv => by rw [(h3 h η hv).1.deriv, (h3 h η hv).2.deriv]
  exact ⟨h2, h3, h4, h4.trans (region_iff hO' hH hg hq hj hΩ hb hΩU)⟩

/-! ## `𝔊 = −(1/κ) √−g (G − 2 lam)` -/

section Curvature

variable {g h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U W : Set Pt}

/-- The symbols of the second kind from the `g^{μν}`, `g^{μν}_σ`. -/
private lemma chr23_jet (hg : Fld 2 g U) {y : Pt} (hy : y ∈ U) (μ ν α : Fin 4) :
    chr23 g μ ν α y = chrG (gup (g y)) (gupd g y) μ ν α := by
  have hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun z => g z μ ν) U := fun μ ν => (hg.2.1 μ ν).of_le (by norm_num)
  have hgup : gup (g y) = (g y)⁻¹ := by
    ext μ ν; rw [gup_apply, Einstein1916.Grundlage.inv_symm (g y) (hg.2.2.1 y hy)]
  have hpg : gupd g y = fun c => Einstein1915.Nov4.gd g c y := by
    funext c μ ν
    show pd (fun z => gup (g z) μ ν) c y = Einstein1915.Nov4.gd g c y μ ν
    rw [show (fun z => gup (g z) μ ν) = fun z => (g z)⁻¹ ν μ from funext fun z => gup_apply (g z) μ ν]
    exact Einstein1915.Nov4.gd_symm' hg.1 hg.2.2.1 hy c ν μ
  rw [chrG, hpg, hgup, Einstein1915.Nov4.ΓJ_jet hg.1 hC1 hg.2.2.1 (fun z hz => (hg.2.2.2 z hz).ne) hy,
    chr23_eq_chr (hg.2.2.1 y hy)]
  simp only [Einstein1915.Nov4.Γ, neg_neg]

private lemma Vfn_contDiffAt (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) (α : Fin 4) : ContDiffAt ℝ 1 (Vfn g α) x := by
  have hg2 : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) x := fun μ ν => (hg.2.1 μ ν x hx).contDiffAt (hg.1.mem_nhds hx)
  have hn := hg.2.2.2 x hx
  have hG : ∀ μ ν, ContDiffAt ℝ 1 (fun z => gup (g z) μ ν) x := fun μ ν => (gup_at hg hx μ ν).of_le (by norm_num)
  have hc : ∀ μ ν τ, ContDiffAt ℝ 1 (chr23 g μ ν τ) x := contDiffAt_chr23 hg2 hn.ne
  have hs : ContDiffAt ℝ 1 (sqrtg g) x :=
    ((jg_det_contDiffAt fun μ ν => (hg2 μ ν).of_le (by norm_num)).neg).sqrt (neg_ne_zero.mpr hn.ne)
  exact hs.mul ((ContDiffAt.sum fun μ _ => (hG α μ).mul (ContDiffAt.sum fun β _ => hc μ β β)).sub
    (ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ => (hG μ ν).mul (hc μ ν α)))

/-- `𝔊 = 𝔊* − (1/κ) Σ ∂V^α/∂x_α`: footnote 2 of p. 1113 with the constants. -/
private lemma Gdens_eq (κ lam : ℝ) (hg : Fld 2 g U) {y : Pt} (hy : y ∈ U) :
    Gdens κ lam g y = GsG κ lam (gup (g y)) (gupd g y) - 1 / κ * ∑ α, pd (Vfn g α) α y := by
  have h1 := (Einstein1918.Energiesatz.eqJet23_field κ lam g U y hg.1 hy
    (fun μ ν => (hg.2.1 μ ν).of_le (by norm_num)) hg.2.2.1 hg.2.2.2).1
  rw [Gdens, eqFn1113 g U y hg hy, h1]
  simp only [Einstein1918.Energiesatz.Gstar, Einstein1918.Energiesatz.GstarP, Einstein1918.Energiesatz.GstarL]
  ring

private lemma gup_gvar {ε : ℝ} {x : Pt} (hs : ∀ μ ν, (gup (g x) + ε • h x) μ ν = (gup (g x) + ε • h x) ν μ)
    (hd : (gup (g x) + ε • h x).det ≠ 0) : gup (gvar g h ε x) = gup (g x) + ε • h x := by
  rw [gup_eq, gvar, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
  ext μ ν; exact hs ν μ

private lemma gv_symm (hg : Fld 2 g U) (hhs : ∀ z μ ν, h z μ ν = h z ν μ) (ε : ℝ) {x : Pt} (hx : x ∈ U) (μ ν : Fin 4) :
    (gup (g x) + ε • h x) μ ν = (gup (g x) + ε • h x) ν μ := by
  simp only [Matrix.add_apply, Matrix.smul_apply, hhs x μ ν, gup_symm (g x) (hg.2.2.1 x hx) μ ν]

private lemma gvar_fld (hg : Fld 2 g U) (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) (hhs : ∀ z μ ν, h z μ ν = h z ν μ)
    {ε : ℝ} (hW : IsOpen W) (hWU : W ⊆ U) (hd : ∀ x ∈ W, (gup (g x) + ε • h x).det < 0) : Fld 2 (gvar g h ε) W := by
  refine ⟨hW, fun μ ν x hx => ?_, fun x hx μ ν => ?_, fun x hx => ?_⟩
  · exact (contDiffAt_inv4 (F := fun z => gup (g z) + ε • h z) (fun i j => Gv_entry hg hh ε (hWU hx) i j)
      (hd x hx).ne μ ν).contDiffWithinAt
  · exact Einstein1916.Grundlage.inv_symm _ (gv_symm hg hhs ε (hWU hx)) μ ν
  · rw [gvar, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_lt_zero.mpr (hd x hx)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
/-- (1), (6), (7), (8), pp. 1111–1113. -/
theorem eqHamiltonCurvature : EqHamiltonCurvature := by
  intro m κ lam M O g q U Ω _ hO hM hg hq hj hΩ hb hΩU
  obtain ⟨O', hO', hH, hj', hdet, h4, h5⟩ := addGM_facts κ lam hO hM hg hj
  have hsub : Ω ⊆ U := subset_closure.trans hΩU
  have key : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      (∀ᶠ ε in 𝓝 (0 : ℝ), IntegrableOn (fun x => Gdens κ lam (gvar g h ε) x
        + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)) Ω) ∧
      HasDerivAt (actionG κ lam M g q h η Ω)
        (-∫ x in Ω, (∑ μ, ∑ ν, E4 (addGM κ lam M) g q μ ν x * h x μ ν + ∑ i, E5 (addGM κ lam M) g q i x * η x i)) 0 := by
    intro h η hv
    obtain ⟨δ, hδ, W, hW, hKW, hWU, hmem⟩ := tubeH hO' hg hq hj' hb hΩU hv
    have hneg : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ W, (gup (g x) + ε • h x).det < 0 := fun ε hε x hx => by
      have e := hdet _ (hmem ε hε x hx)
      rwa [jetV_of] at e
    have hF : ∀ ε ∈ Metric.ball (0 : ℝ) δ, Fld 2 (gvar g h ε) W := fun ε hε => gvar_fld hg hv.1 hv.2.1 hW hWU (hneg ε hε)
    have hgu : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ W, gup (gvar g h ε x) = gup (g x) + ε • h x := fun ε hε x hx =>
      gup_gvar (gv_symm hg hv.2.1 ε (hWU hx)) (hneg ε hε x hx).ne
    have hgd : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ W, gupd (gvar g h ε) x = gupd g x + ε • jetU h x := by
      intro ε hε x hx
      funext c μ ν
      rw [← pd_Gv hg hv.1 ε (hWU hx) c μ ν]
      refine pd_eq_of_eventuallyEq ?_ c
      filter_upwards [hW.mem_nhds hx] with z hz
      rw [hgu ε hε z hz]
    have h0δ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
    have h1 := region1 hO' hH hg hq hj' hΩ hb hΩU hv
    suffices hs : ∀ᶠ ε in 𝓝 (0 : ℝ), IntegrableOn (fun x => Gdens κ lam (gvar g h ε) x
        + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)) Ω ∧
        actionG κ lam M g q h η Ω ε = action1 (addGM κ lam M) g q h η Ω ε
          + -(1 / κ) * ∫ x in Ω, ∑ α, pd (Vfn (gvar g h 0) α) α x from
      ⟨hs.mono fun _ e => e.1, (h1.2.add_const (-(1 / κ) * ∫ x in Ω, ∑ α, pd (Vfn (gvar g h 0) α) α x)).congr_of_eventuallyEq
        (hs.mono fun _ e => e.2)⟩
    filter_upwards [Metric.ball_mem_nhds 0 hδ, h1.1] with ε hε hi1
    have hiV : IntegrableOn (fun x => ∑ α, pd (Vfn (gvar g h ε) α) α x) Ω :=
      integrable_finsetSum _ fun α _ => intOn hb fun x hx => contAt_pd (Vfn_contDiffAt (hF ε hε) (hKW hx) α) α
    have hpt : ∀ x ∈ Ω, Gdens κ lam (gvar g h ε) x + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x) =
        addGM κ lam M (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)
          + -(1 / κ) * ∑ α, pd (Vfn (gvar g h ε) α) α x := by
      intro x hx
      have hxW := hKW (subset_closure hx)
      rw [Gdens_eq κ lam (hF ε hε) hxW, hgu ε hε x hxW, hgd ε hε x hxW, addGM]
      ring
    have hfl : ∫ x in Ω, ∑ α, pd (Vfn (gvar g h ε) α) α x = ∫ x in Ω, ∑ α, pd (Vfn (gvar g h 0) α) α x := by
      refine flux_eq hW (fun α x hx => Vfn_contDiffAt (hF ε hε) hx α) (fun α x hx => Vfn_contDiffAt (hF 0 h0δ) hx α)
        hΩ hb hKW fun α x hx => ?_
      have hxW := hKW (frontier_subset_closure hx)
      obtain ⟨e1, e2, -⟩ := hv.2.2.2 x hx
      have hm : gvar g h ε x = gvar g h 0 x := by simp only [gvar, e1, smul_zero]
      have hdj : gupd (gvar g h ε) x = gupd (gvar g h 0) x := by
        rw [hgd ε hε x hxW, hgd 0 h0δ x hxW, e2, smul_zero, smul_zero]
      simp only [Vfn, sqrtg, chr23_jet (hF ε hε) hxW, chr23_jet (hF 0 h0δ) hxW, hm, hdj]
    refine ⟨(hi1.add (hiV.const_mul (-(1 / κ)))).congr_fun (fun x hx => (hpt x hx).symm) hΩ.measurableSet, ?_⟩
    rw [actionG, setIntegral_congr_fun hΩ.measurableSet hpt, integral_add hi1 (hiV.const_mul _), integral_const_mul, hfl,
      action1]
  refine ⟨fun h η hv => ?_, ?_⟩
  · obtain ⟨hi, hk⟩ := key h η hv
    have he : ∫ x in Ω, (∑ μ, ∑ ν, E4 (addGM κ lam M) g q μ ν x * h x μ ν + ∑ i, E5 (addGM κ lam M) g q i x * η x i) =
        ∫ x in Ω, (∑ μ, ∑ ν, (E7 κ lam g μ ν x - dMg M g q μ ν x) * h x μ ν + ∑ i, E8 M g q i x * η x i) :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx => by simp only [h4 x (hsub hx), h5]
    rw [he] at hk
    exact ⟨hi, hk⟩
  · have h6 : (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
          deriv (actionG κ lam M g q h η Ω) 0 = 0) ↔
        ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
          deriv (action1 (addGM κ lam M) g q h η Ω) 0 = 0 :=
      forall₃_congr fun h η hv => by
        rw [(key h η hv).2.deriv, (region1 hO' hH hg hq hj' hΩ hb hΩU hv).2.deriv]
    rw [h6, region_iff hO' hH hg hq hj' hΩ hb hΩU]
    refine and_congr (forall₂_congr fun x hx => forall₂_congr fun μ ν => ?_)
      (forall₂_congr fun x _ => forall_congr' fun i => by rw [h5])
    rw [h4 x (hsub hx), sub_eq_zero]

end Curvature

end Einstein1916.Hamilton
