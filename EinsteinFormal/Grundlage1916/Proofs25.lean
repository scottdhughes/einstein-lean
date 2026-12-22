import EinsteinFormal.Grundlage1916.Statements25
import EinsteinFormal.Grundlage1916.Proofs24

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 9, leg 25

The nineteen Props of `Statements25.lean`.

* Families: (ε, λ) ↦ X ε λ is C² on ℝ × ℝ; its partials are its Fréchet derivative applied to (1, 0) and (0, 1)
  (`fam_hasDerivAt_eps`, `fam_hasDerivAt_lam`), and δ(dx/dλ) = dδx/dλ is the symmetry of the second derivative
  (`ContDiffAt.isSymmSndFDerivAt`, `deltaComm`).
* δw (`hasDerivAt_dsdl_family`): the chain rule through `quad` (`hasDerivAt_quad`, no symmetry) and `Real.sqrt`, then
  the print's form by symmetrizing (`deltaW_sym`).
* (20a), δ∫ = ∫δ (`hasDerivAt_len_family`): differentiation under the integral sign
  (`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`), on a set [−δ/2, δ/2] × [λ₁, λ₂] inside the
  open set where X is in U and w² > 0 (`generalized_tube_lemma`), where the derivative is bounded (compactness).
* (20b), the partial integration (`partial_integration`): the fundamental theorem of calculus for Σ_σ P_σ η_σ with
  P_σ = g_{μσ} ẋ_μ / w, C¹ on the open set `good` of parameters where x is in U and w² > 0.
* (20c) (`kappa_eq_zero_of_test`): the fundamental lemma of the calculus of variations
  (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), then continuity, from almost everywhere to everywhere on
  (λ₁, λ₂) and to the closed interval.
* (20) (`stationary_iff_kappa`): the first variation is −∫ κ_σ δx_σ dλ (`firstVariation`); for ⇒ the family x + ε η
  with η smooth and supported inside (λ₁, λ₂).
* The arc length: λ = s gives w = 1 by the fundamental theorem of calculus (`dsdl_eq_one_of_arc`); with w = 1 the
  derivative of w vanishes on [λ₁, λ₂], at the endpoints through one-sided derivatives (`uniqueDiffOn_Icc`), which
  gives the display after (20c) (`kappa_arc`); (20d), (22) and (23) are finite sums (`arc_form_eq_bracket`,
  `multiply_gup`, `chr23_eq`). Reparametrization: P_σ is unchanged when dφ/dt > 0 and w scales by |dφ/dt|
  (`pmom_comp`, `dsdl_comp`, `kappa_comp`, `stationary_comp`). Existence (`arc_exists`): the speed is extended to ℝ
  as V = ρ w + (1 − ρ) m, with ρ a smooth bump (`Real.smoothTransition`) equal to 1 on [λ₁, λ₂] and m the least speed
  near [λ₁, λ₂]; S = ∫V is a C² increasing bijection of ℝ (`Continuous.surjective`), whose inverse is C²
  (`Homeomorph.contDiff_symm_deriv`).
* Coordinates: ds is invariant under (11) (`dsdl_inv`, through leg 24's `quad_cov2` and the fderiv–jac bridge), so
  ∫ds is (`len_coord_inv`), and so is stationarity, a family being carried over by e or e⁻¹ (`stationary_coord_inv`).
* The null control (`eqNullNotStationary`): w² = 2ε(1 − 2λ) + ε²(1 − 2λ)² along `nullFamily ε`, at least ε on
  [0, ¼]; a derivative 0 at ε = 0 would give √ε/4 ≤ ε for small ε > 0.
* The straight line λ ↦ λ e₄ in the constant field (4) is stationary (`flat_line_stationary`), so `Stationary` is not
  empty.
* Further lemmas: (20d) ⟺ (22) wherever det g ≠ 0, with no symmetry (`multiply_gup_det`); the symmetry needed by
  `EqDeltaW` and by `EqChr23` (`deltaW_needs_symm`, `chr23_needs_symm`, explicit counterexamples); every C² curve
  stationary where w² ≤ 0 (`stationary_of_wsq_nonpos`); κ_σ under a reversed or decreasing parameter, the factor |dφ/dt|
  (`kappa_reverse`, by `deriv_comp_neg`; `kappa_comp_neg`); the null line over families of causal, future-directed
  curves, whose ∫ds is 0 (`len_causal_null`, `nullLine_causal_family`: an integral of a nonnegative continuous function
  that vanishes); a stationary line that is no extremum, in the signature (4) (`stationary_not_extremum` in
  `saddleMetric`, with polynomial families, √(1 + t) bounded above by 1 + t/2 and below by 1 + t/2 − t²/2, and the
  integrals by the fundamental theorem of calculus).
-/

namespace Einstein1916.Grundlage

open Einstein1915.Nov4 (Pt pd br chr)
open Matrix Finset MeasureTheory Set Filter Topology
open scoped Interval ContDiff

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}

/-! ## Auxiliary lemmas -/

theorem fderiv_apply_sum (f : Pt → ℝ) (y v : Pt) : fderiv ℝ f y v = ∑ ν, v ν * pd f ν y := by
  have hv : v = ∑ ν, v ν • (Pi.single ν (1 : ℝ) : Pt) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, pd]

/-- The derivative of w² along any differentiable family of points p and velocities v (no symmetry). -/
theorem hasDerivAt_quad {p v : ℝ → Pt} {dp dv : Pt} {e : ℝ} (hp : HasDerivAt p dp e)
    (hv : HasDerivAt v dv e) (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (p e)) :
    HasDerivAt (fun ε => quad (g (p ε)) (v ε))
      (∑ μ, ∑ ν, ((∑ σ, dp σ * pd (fun y => g y μ ν) σ (p e)) * v e μ * v e ν
        + g (p e) μ ν * dv μ * v e ν + g (p e) μ ν * v e μ * dv ν)) e := by
  have hvi : ∀ i, HasDerivAt (fun ε => v ε i) (dv i) e := hasDerivAt_pi.mp hv
  unfold quad
  apply HasDerivAt.fun_sum; intro μ _
  apply HasDerivAt.fun_sum; intro ν _
  have hG : HasDerivAt (fun ε => g (p ε) μ ν) (∑ σ, dp σ * pd (fun y => g y μ ν) σ (p e)) e := by
    have := (hg μ ν).hasFDerivAt.comp_hasDerivAt e hp
    rwa [fderiv_apply_sum] at this
  have := (hG.mul (hvi μ)).mul (hvi ν)
  convert this using 1; simp only [Pi.mul_apply]; ring

theorem hasDerivAt_sqrt_quad {p v : ℝ → Pt} {dp dv : Pt} {e : ℝ} (hp : HasDerivAt p dp e)
    (hv : HasDerivAt v dv e) (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (p e))
    (hpos : 0 < quad (g (p e)) (v e)) :
    HasDerivAt (fun ε => Real.sqrt (quad (g (p ε)) (v ε)))
      ((∑ μ, ∑ ν, ((∑ σ, dp σ * pd (fun y => g y μ ν) σ (p e)) * v e μ * v e ν
        + g (p e) μ ν * dv μ * v e ν + g (p e) μ ν * v e μ * dv ν))
        / (2 * Real.sqrt (quad (g (p e)) (v e)))) e :=
  (hasDerivAt_quad hp hv hg).sqrt hpos.ne'

/-- The symmetric form of the derivative: the print's δw. -/
theorem deltaW_sym (G : Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ μ ν, G μ ν = G ν μ) (P : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (u dx dv : Pt) :
    ∑ μ, ∑ ν, ((∑ σ, dx σ * P μ ν σ) * u μ * u ν + G μ ν * dv μ * u ν + G μ ν * u μ * dv ν)
      = 2 * (1 / 2 * ∑ σ, ∑ μ, ∑ ν, P μ ν σ * u μ * u ν * dx σ + ∑ μ, ∑ ν, G μ ν * u μ * dv ν) := by
  have h1 : ∑ μ, ∑ ν, G μ ν * dv μ * u ν = ∑ μ, ∑ ν, G μ ν * u μ * dv ν := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by rw [hs]; ring
  have h2 : ∑ μ, ∑ ν, (∑ σ, dx σ * P μ ν σ) * u μ * u ν = ∑ σ, ∑ μ, ∑ ν, P μ ν σ * u μ * u ν * dx σ := by
    simp only [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun σ _ => sum_congr rfl fun ν _ => by ring
  simp only [Finset.sum_add_distrib, h1, h2]; ring

/-! ## Families: partial derivatives of ↿X -/

section Family

variable {X : ℝ → ℝ → Pt} (hX : ContDiff ℝ 2 (fun p : ℝ × ℝ => X p.1 p.2))
include hX

theorem fam_diff : Differentiable ℝ (fun p : ℝ × ℝ => X p.1 p.2) :=
  hX.differentiable (by norm_num)

theorem fam_hasDerivAt_lam (ε l : ℝ) :
    HasDerivAt (X ε) (fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2) (ε, l) (0, 1)) l := by
  have h1 : HasDerivAt (fun l : ℝ => ((ε, l) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) l :=
    (hasDerivAt_const l ε).prodMk (hasDerivAt_id l)
  exact ((fam_diff hX) (ε, l)).hasFDerivAt.comp_hasDerivAt l h1

theorem fam_hasDerivAt_eps (ε l : ℝ) :
    HasDerivAt (fun ε => X ε l) (fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2) (ε, l) (1, 0)) ε := by
  have h1 : HasDerivAt (fun ε : ℝ => ((ε, l) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) ε :=
    (hasDerivAt_id ε).prodMk (hasDerivAt_const ε l)
  exact ((fam_diff hX) (ε, l)).hasFDerivAt.comp_hasDerivAt ε h1

theorem fam_deriv_lam (ε l : ℝ) : deriv (X ε) l = fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2) (ε, l) (0, 1) :=
  (fam_hasDerivAt_lam hX ε l).deriv

theorem fam_D_C1 : ContDiff ℝ 1 (fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2)) :=
  hX.fderiv_right (by norm_num)

/-- The second partials: ε ↦ D (ε, l) w and l ↦ D (ε, l) w. -/
theorem fam_hasDerivAt_D_eps (ε l : ℝ) (w : ℝ × ℝ) :
    HasDerivAt (fun ε => fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2) (ε, l) w)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2)) (ε, l) (1, 0) w) ε := by
  have h1 : HasDerivAt (fun ε : ℝ => ((ε, l) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) ε :=
    (hasDerivAt_id ε).prodMk (hasDerivAt_const ε l)
  have hD := (((fam_D_C1 hX).differentiable (by norm_num)) (ε, l)).hasFDerivAt.comp_hasDerivAt ε h1
  exact (ContinuousLinearMap.apply ℝ Pt w).hasFDerivAt.comp_hasDerivAt ε hD

theorem fam_hasDerivAt_D_lam (ε l : ℝ) (w : ℝ × ℝ) :
    HasDerivAt (fun l => fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2) (ε, l) w)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2)) (ε, l) (0, 1) w) l := by
  have h1 : HasDerivAt (fun l : ℝ => ((ε, l) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) l :=
    (hasDerivAt_const l ε).prodMk (hasDerivAt_id l)
  have hD := (((fam_D_C1 hX).differentiable (by norm_num)) (ε, l)).hasFDerivAt.comp_hasDerivAt l h1
  exact (ContinuousLinearMap.apply ℝ Pt w).hasFDerivAt.comp_hasDerivAt l hD

theorem fam_symm (p : ℝ × ℝ) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2)) p v w
      = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2)) p w v :=
  (hX.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) v w

/-- δ(dx_ν/dλ) = dδx_ν/dλ. -/
theorem deltaComm (l : ℝ) (ν : Fin 4) :
    HasDerivAt (fun ε => deriv (X ε) l ν) (deriv (fun l' => deriv (fun ε => X ε l' ν) 0) l) 0 := by
  set D := fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2)
  have hL : (fun ε => deriv (X ε) l ν) = fun ε => D (ε, l) (0, 1) ν := by
    funext ε; rw [fam_deriv_lam hX]
  have hR : (fun l' => deriv (fun ε => X ε l' ν) 0) = fun l' => D (0, l') (1, 0) ν := by
    funext l'
    exact (hasDerivAt_pi.mp (fam_hasDerivAt_eps hX 0 l') ν).deriv
  rw [hL, hR]
  have h1 := hasDerivAt_pi.mp (fam_hasDerivAt_D_eps hX 0 l (0, 1)) ν
  have h2 := hasDerivAt_pi.mp (fam_hasDerivAt_D_lam hX 0 l (1, 0)) ν
  rw [h2.deriv]
  convert h1 using 1
  rw [fam_symm hX]

end Family

/-! ## δw (p. 791) -/

theorem hasDerivAt_dsdl_family (X : ℝ → ℝ → Pt) (l : ℝ) (dx dv : Pt) (h1 : HasDerivAt (fun ε => X ε l) dx 0)
    (h2 : HasDerivAt (fun ε => deriv (X ε) l) dv 0)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (X 0 l))
    (hs : ∀ μ ν, g (X 0 l) μ ν = g (X 0 l) ν μ) (hw : 0 < wsq g (X 0) l) :
    HasDerivAt (fun ε => dsdl g (X ε) l)
      (1 / dsdl g (X 0) l * (1 / 2 * ∑ σ, ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (X 0 l) * deriv (X 0) l μ
          * deriv (X 0) l ν * dx σ + ∑ μ, ∑ ν, g (X 0 l) μ ν * deriv (X 0) l μ * dv ν)) 0 := by
  have := hasDerivAt_sqrt_quad (p := fun ε => X ε l) (v := fun ε => deriv (X ε) l) h1 h2 hg hw
  convert this using 1
  · funext ε; rfl
  rw [deltaW_sym (g (X 0 l)) hs (fun μ ν σ => pd (fun y => g y μ ν) σ (X 0 l))]
  have hq : Real.sqrt (wsq g (X 0) l) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  unfold dsdl
  rw [show wsq g (X 0) l = quad (g (X 0 l)) (deriv (X 0) l) from rfl] at hq ⊢
  field_simp

/-! ## (20a): δ∫ = ∫δ -/

theorem continuousOn_pd {f : Pt → ℝ} {U : Set Pt} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (σ : Fin 4) :
    ContinuousOn (fun y => pd f σ y) U :=
  (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_len_family {X : ℝ → ℝ → Pt} (U : Set Pt) (l1 l2 : ℝ) (hU : IsOpen U)
    (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hX : ContDiff ℝ 2 (fun p : ℝ × ℝ => X p.1 p.2)) (hl : l1 ≤ l2)
    (hXU : ∀ l ∈ Icc l1 l2, X 0 l ∈ U) (hw : ∀ l ∈ Icc l1 l2, 0 < wsq g (X 0) l) :
    HasDerivAt (fun ε => len g (X ε) l1 l2) (∫ l in l1..l2, deriv (fun ε => dsdl g (X ε) l) 0) 0 := by
  set Φ : ℝ × ℝ → Pt := fun p => X p.1 p.2 with hΦ
  set D := fderiv ℝ Φ with hD
  set V : ℝ × ℝ → Pt := fun p => D p (0, 1) with hV
  set Xe : ℝ × ℝ → Pt := fun p => D p (1, 0) with hXe
  set DV : ℝ × ℝ → Pt := fun p => fderiv ℝ D p (1, 0) (0, 1) with hDV
  set wq : ℝ × ℝ → ℝ := fun p => quad (g (Φ p)) (V p) with hwq
  set E : ℝ × ℝ → ℝ := fun p => (∑ μ, ∑ ν, ((∑ σ, Xe p σ * pd (fun y => g y μ ν) σ (Φ p)) * V p μ * V p ν
        + g (Φ p) μ ν * DV p μ * V p ν + g (Φ p) μ ν * V p μ * DV p ν)) / (2 * Real.sqrt (wq p)) with hE
  have hΦc : Continuous Φ := hX.continuous
  have hDc : Continuous D := (fam_D_C1 hX).continuous
  have hVc : Continuous V := hDc.clm_apply continuous_const
  have hXec : Continuous Xe := hDc.clm_apply continuous_const
  have hDDc : Continuous (fderiv ℝ D) := (fam_D_C1 hX).continuous_fderiv (by norm_num)
  have hDVc : Continuous DV := (hDDc.clm_apply continuous_const).clm_apply continuous_const
  set W := Φ ⁻¹' U with hW
  have hWo : IsOpen W := hU.preimage hΦc
  have hgc : ∀ μ ν, ContinuousOn (fun p => g (Φ p) μ ν) W := fun μ ν =>
    (hg μ ν).continuousOn.comp hΦc.continuousOn (fun p hp => hp)
  have hpdc : ∀ μ ν σ, ContinuousOn (fun p => pd (fun y => g y μ ν) σ (Φ p)) W := fun μ ν σ =>
    (continuousOn_pd hU (hg μ ν) σ).comp hΦc.continuousOn (fun p hp => hp)
  have hVi : ∀ i, Continuous fun p => V p i := fun i => (continuous_apply i).comp hVc
  have hXei : ∀ i, Continuous fun p => Xe p i := fun i => (continuous_apply i).comp hXec
  have hDVi : ∀ i, Continuous fun p => DV p i := fun i => (continuous_apply i).comp hDVc
  have hwqc : ContinuousOn wq W := by
    simp only [hwq, quad]
    refine continuousOn_finsetSum _ fun σ _ => continuousOn_finsetSum _ fun τ _ => ?_
    exact ((hgc σ τ).mul (hVi σ).continuousOn).mul (hVi τ).continuousOn
  set O := W ∩ wq ⁻¹' Ioi 0 with hO
  have hOo : IsOpen O := hwqc.isOpen_inter_preimage hWo isOpen_Ioi
  have hOW : O ⊆ W := inter_subset_left
  have hs1 : ∀ μ ν, ContinuousOn (fun p => ∑ σ, Xe p σ * pd (fun y => g y μ ν) σ (Φ p)) W := fun μ ν =>
    continuousOn_finsetSum _ fun σ _ => (hXei σ).continuousOn.mul (hpdc μ ν σ)
  have hEc : ContinuousOn E O := by
    have hnum : ContinuousOn (fun p => ∑ μ, ∑ ν, ((∑ σ, Xe p σ * pd (fun y => g y μ ν) σ (Φ p)) * V p μ * V p ν
        + g (Φ p) μ ν * DV p μ * V p ν + g (Φ p) μ ν * V p μ * DV p ν)) O := by
      refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
      refine ((((hs1 μ ν).mul
        (hVi μ).continuousOn).mul (hVi ν).continuousOn).add
        (((hgc μ ν).mul (hDVi μ).continuousOn).mul (hVi ν).continuousOn)).add
        (((hgc μ ν).mul (hVi μ).continuousOn).mul (hDVi ν).continuousOn) |>.mono hOW
    have hden : ContinuousOn (fun p => 2 * Real.sqrt (wq p)) O := (continuousOn_const.mul (hwqc.sqrt)).mono hOW
    exact hnum.div hden fun p hp => (mul_pos two_pos (Real.sqrt_pos.mpr hp.2)).ne'
  have hfun : ∀ ε l, dsdl g (X ε) l = Real.sqrt (wq (ε, l)) := by
    intro ε l; simp only [dsdl, wsq, fam_deriv_lam hX]; rfl
  have hpt : ∀ ε l, (ε, l) ∈ O → HasDerivAt (fun ε => dsdl g (X ε) l) (E (ε, l)) ε := by
    intro ε l hp
    have hf2 : (fun ε => dsdl g (X ε) l) = fun ε => Real.sqrt (quad (g (Φ (ε, l))) (V (ε, l))) := by
      funext ε'; exact hfun ε' l
    rw [hf2]
    have hp1 : HasDerivAt (fun ε => Φ (ε, l)) (Xe (ε, l)) ε := fam_hasDerivAt_eps hX ε l
    have hv1 : HasDerivAt (fun ε => V (ε, l)) (DV (ε, l)) ε := fam_hasDerivAt_D_eps hX ε l (0, 1)
    have hgd : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (Φ (ε, l)) := fun μ ν =>
      ((hg μ ν).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp.1)
    exact hasDerivAt_sqrt_quad hp1 hv1 hgd hp.2
  have hsub : ({0} : Set ℝ) ×ˢ Icc l1 l2 ⊆ O := by
    rintro ⟨e, l⟩ ⟨he, hl'⟩
    simp only [mem_singleton_iff] at he
    subst he
    refine ⟨hXU l hl', ?_⟩
    have h := hw l hl'
    rw [wsq, fam_deriv_lam hX] at h
    exact h
  obtain ⟨u, v, hu, -, h0u, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hOo hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu 0 (h0u (mem_singleton 0))
  have hC : Icc (-(δ / 2)) (δ / 2) ×ˢ Icc l1 l2 ⊆ O := by
    rintro ⟨e, l⟩ ⟨he, hl'⟩
    apply huv ⟨hball ?_, hKv hl'⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [he.1, he.2]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hEc.mono hC)
  have hs : Ioo (-(δ / 2)) (δ / 2) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hIoc : ∀ t ∈ Ι l1 l2, t ∈ Icc l1 l2 := by
    intro t ht; rw [uIoc_of_le hl] at ht; exact ⟨ht.1.le, ht.2⟩
  have h0 : (0 : ℝ) ∈ Icc (-(δ / 2)) (δ / 2) := ⟨by linarith, by linarith⟩
  have hFc : ∀ ε ∈ Icc (-(δ / 2)) (δ / 2), ContinuousOn (fun l => dsdl g (X ε) l) (Icc l1 l2) := by
    intro ε hε
    have : (fun l => dsdl g (X ε) l) = fun l => Real.sqrt (wq (ε, l)) := funext fun l => hfun ε l
    rw [this]
    exact (hwqc.comp (Continuous.continuousOn (by fun_prop)) fun l hl' => (hC ⟨hε, hl'⟩).1).sqrt
  have hEl : ∀ ε ∈ Icc (-(δ / 2)) (δ / 2), ContinuousOn (fun l => E (ε, l)) (Icc l1 l2) := fun ε hε =>
    hEc.comp (Continuous.continuousOn (by fun_prop)) fun l hl' => hC ⟨hε, hl'⟩
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun ε l => dsdl g (X ε) l) (F' := fun ε l => E (ε, l)) (bound := fun _ => M) hs
    (by
      filter_upwards [hs] with ε hε
      exact ((hFc ε (Ioo_subset_Icc_self hε)).mono hIoc).aestronglyMeasurable (μ := volume) measurableSet_uIoc)
    ((hFc 0 h0).intervalIntegrable_of_Icc hl)
    (((hEl 0 h0).mono hIoc).aestronglyMeasurable (μ := volume) measurableSet_uIoc)
    (Eventually.of_forall fun t ht ε hε => hM (ε, t) ⟨Ioo_subset_Icc_self hε, hIoc t ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht ε hε => hpt ε t (hC ⟨Ioo_subset_Icc_self hε, hIoc t ht⟩))
  have hint : ∫ l in l1..l2, deriv (fun ε => dsdl g (X ε) l) 0 = ∫ l in l1..l2, E (0, l) := by
    apply intervalIntegral.integral_congr
    intro l hl'
    rw [uIcc_of_le hl] at hl'
    exact (hpt 0 l (hC ⟨h0, hl'⟩)).deriv
  rw [hint]
  exact key.2

/-! ## A curve: regularity on the open set of good parameters -/

section Curve

variable {x : ℝ → Pt} {U : Set Pt}

theorem deriv_C1 (hx : ContDiff ℝ 2 x) : ContDiff ℝ 1 (deriv x) := by
  have h : ContDiff ℝ (1 + 1) x := by norm_num; exact hx
  exact h.deriv'

/-- The parameters where the curve lies in U and w² > 0. -/
def good (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt) (U : Set Pt) : Set ℝ :=
  x ⁻¹' U ∩ {l | 0 < wsq g x l}

theorem dx_C1 (hx : ContDiff ℝ 2 x) (i : Fin 4) : ContDiff ℝ 1 (fun l => deriv x l i) :=
  contDiff_pi.mp (deriv_C1 hx) i

theorem gx_C1 (hx : ContDiff ℝ 2 x) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (μ ν : Fin 4) :
    ContDiffOn ℝ 1 (fun l => g (x l) μ ν) (x ⁻¹' U) :=
  (hg μ ν).comp (hx.of_le (by norm_num)).contDiffOn (fun _ hl => hl)

theorem wsq_C1 (hx : ContDiff ℝ 2 x) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) :
    ContDiffOn ℝ 1 (fun l => wsq g x l) (x ⁻¹' U) := by
  simp only [wsq, quad]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => ?_
  exact ((gx_C1 hx hg σ τ).mul (dx_C1 hx σ).contDiffOn).mul (dx_C1 hx τ).contDiffOn

theorem good_open (hU : IsOpen U) (hx : ContDiff ℝ 2 x) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) :
    IsOpen (good g x U) := by
  have h := (wsq_C1 hx hg).continuousOn.isOpen_inter_preimage (hU.preimage hx.continuous) (isOpen_Ioi (a := (0 : ℝ)))
  have he : good g x U = x ⁻¹' U ∩ (fun l => wsq g x l) ⁻¹' Ioi 0 := Set.ext fun _ => Iff.rfl
  rw [he]; exact h

theorem dsdl_C1 (hx : ContDiff ℝ 2 x) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) :
    ContDiffOn ℝ 1 (fun l => dsdl g x l) (good g x U) :=
  ((wsq_C1 hx hg).mono inter_subset_left).sqrt fun _ hl => hl.2.ne'

theorem dsdl_pos {l : ℝ} (hl : l ∈ good g x U) : 0 < dsdl g x l := Real.sqrt_pos.mpr hl.2

theorem pmom_C1 (hx : ContDiff ℝ 2 x) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (σ : Fin 4) :
    ContDiffOn ℝ 1 (fun l => (∑ μ, g (x l) μ σ * deriv x l μ) / dsdl g x l) (good g x U) := by
  refine ContDiffOn.div ?_ (dsdl_C1 hx hg) fun l hl => (dsdl_pos hl).ne'
  exact ContDiffOn.sum fun μ _ => ((gx_C1 hx hg μ σ).mono inter_subset_left).mul (dx_C1 hx μ).contDiffOn

set_option maxHeartbeats 1000000 in
theorem qterm_cont (hU : IsOpen U) (hx : ContDiff ℝ 2 x) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (σ : Fin 4) :
    ContinuousOn (fun l => 1 / (2 * dsdl g x l)
      * ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ * deriv x l ν) (good g x U) := by
  apply ContinuousOn.fun_mul
  · refine continuousOn_const.div (continuousOn_const.mul (dsdl_C1 hx hg).continuousOn) fun l hl => ?_
    exact (mul_pos two_pos (dsdl_pos hl)).ne'
  · refine continuousOn_finsetSum _ fun μ _ => ?_
    refine continuousOn_finsetSum _ fun ν _ => ?_
    refine (((continuousOn_pd hU (hg μ ν) σ).comp hx.continuous.continuousOn fun l (hl : l ∈ good g x U) => hl.1).mul
      (dx_C1 hx μ).continuous.continuousOn).mul (dx_C1 hx ν).continuous.continuousOn

theorem kappa_cont (hU : IsOpen U) (hx : ContDiff ℝ 2 x) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (σ : Fin 4) : ContinuousOn (fun l => kappa g x σ l) (good g x U) := by
  unfold kappa
  exact ((pmom_C1 hx hg σ).continuousOn_deriv_of_isOpen (good_open hU hx hg) le_rfl).sub (qterm_cont hU hx hg σ)

theorem pmom_hasDerivAt (hU : IsOpen U) (hx : ContDiff ℝ 2 x) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (σ : Fin 4) {l : ℝ} (hl : l ∈ good g x U) :
    HasDerivAt (fun l => (∑ μ, g (x l) μ σ * deriv x l μ) / dsdl g x l)
      (deriv (fun l => (∑ μ, g (x l) μ σ * deriv x l μ) / dsdl g x l) l) l :=
  (((pmom_C1 hx hg σ).differentiableOn (by norm_num) l hl).differentiableAt
    ((good_open hU hx hg).mem_nhds hl)).hasDerivAt

/-! ## (20b): partial integration -/

theorem partial_integration {l1 l2 : ℝ} (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hx : ContDiff ℝ 2 x) (hl : l1 ≤ l2) (hgood : Icc l1 l2 ⊆ good g x U)
    (η : ℝ → Pt) (hη : ContDiff ℝ 1 η) (h1 : η l1 = 0) (h2 : η l2 = 0) :
    ∫ l in l1..l2, 1 / dsdl g x l * (1 / 2 * ∑ σ, ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ
        * deriv x l ν * η l σ + ∑ μ, ∑ ν, g (x l) μ ν * deriv x l μ * deriv η l ν)
      = -∫ l in l1..l2, ∑ σ, kappa g x σ l * η l σ := by
  set P : Fin 4 → ℝ → ℝ := fun σ l => (∑ μ, g (x l) μ σ * deriv x l μ) / dsdl g x l with hP
  set Q : Fin 4 → ℝ → ℝ := fun σ l => 1 / (2 * dsdl g x l)
      * ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ * deriv x l ν with hQ
  have hk : ∀ σ l, kappa g x σ l = deriv (P σ) l - Q σ l := fun σ l => rfl
  have hηd : ∀ σ l, HasDerivAt (fun l => η l σ) (deriv η l σ) l := fun σ l =>
    hasDerivAt_pi.mp ((hη.differentiable (by norm_num) l).hasDerivAt) σ
  have hηc : ∀ σ, Continuous fun l => η l σ := fun σ => (continuous_apply σ).comp hη.continuous
  have hdηc : ∀ σ, Continuous fun l => deriv η l σ := fun σ =>
    (continuous_apply σ).comp (hη.continuous_deriv le_rfl)
  have hPc : ∀ σ, ContinuousOn (P σ) (Icc l1 l2) := fun σ => (pmom_C1 hx hg σ).continuousOn.mono hgood
  have hdPc : ∀ σ, ContinuousOn (deriv (P σ)) (Icc l1 l2) := fun σ =>
    ((pmom_C1 hx hg σ).continuousOn_deriv_of_isOpen (good_open hU hx hg) le_rfl).mono hgood
  have hkc : ∀ σ, ContinuousOn (fun l => kappa g x σ l) (Icc l1 l2) := fun σ =>
    (kappa_cont hU hx hg σ).mono hgood
  have hF : ∀ l ∈ uIcc l1 l2, HasDerivAt (fun l => ∑ σ, P σ l * η l σ)
      (∑ σ, (deriv (P σ) l * η l σ + P σ l * deriv η l σ)) l := by
    intro l hl'
    rw [uIcc_of_le hl] at hl'
    exact HasDerivAt.fun_sum fun σ _ => (pmom_hasDerivAt hU hx hg σ (hgood hl')).mul (hηd σ l)
  have hint1 : IntervalIntegrable (fun l => ∑ σ, (deriv (P σ) l * η l σ + P σ l * deriv η l σ)) volume l1 l2 :=
    ContinuousOn.intervalIntegrable_of_Icc hl (continuousOn_finsetSum _ fun σ _ =>
      ((hdPc σ).mul (hηc σ).continuousOn).add ((hPc σ).mul (hdηc σ).continuousOn))
  have hint2 : IntervalIntegrable (fun l => ∑ σ, kappa g x σ l * η l σ) volume l1 l2 :=
    ContinuousOn.intervalIntegrable_of_Icc hl (continuousOn_finsetSum _ fun σ _ =>
      (hkc σ).mul (hηc σ).continuousOn)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint1
  simp only [h1, h2, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at hFTC
  have hpt : ∀ l, 1 / dsdl g x l * (1 / 2 * ∑ σ, ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ
        * deriv x l ν * η l σ + ∑ μ, ∑ ν, g (x l) μ ν * deriv x l μ * deriv η l ν)
      = ∑ σ, (deriv (P σ) l * η l σ + P σ l * deriv η l σ) - ∑ σ, kappa g x σ l * η l σ := by
    intro l
    have e1 : ∑ σ, (deriv (P σ) l * η l σ + P σ l * deriv η l σ) - ∑ σ, kappa g x σ l * η l σ
        = ∑ σ, P σ l * deriv η l σ + ∑ σ, Q σ l * η l σ := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun σ _ => by rw [hk]; ring
    have hB : ∑ μ, ∑ ν, g (x l) μ ν * deriv x l μ * deriv η l ν
        = ∑ ν, (∑ μ, g (x l) μ ν * deriv x l μ) * deriv η l ν := by
      rw [Finset.sum_comm]; exact sum_congr rfl fun ν _ => by rw [Finset.sum_mul]
    have hA : ∑ σ, ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ * deriv x l ν * η l σ
        = ∑ σ, (∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ * deriv x l ν) * η l σ :=
      sum_congr rfl fun σ _ => by simp only [Finset.sum_mul]
    rw [e1, hB, hA, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_comm]
    congr 1 <;> exact sum_congr rfl fun σ _ => by simp only [hP, hQ]; ring
  rw [intervalIntegral.integral_congr (fun l _ => hpt l), intervalIntegral.integral_sub hint1 hint2, hFTC]
  ring

/-! ## (20c): the free choice of the δx_σ -/

theorem kappa_eq_zero_of_test {l1 l2 : ℝ} (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hx : ContDiff ℝ 2 x) (hl : l1 < l2) (hgood : Icc l1 l2 ⊆ good g x U)
    (h : ∀ η : ℝ → Pt, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo l1 l2 →
      ∫ l in l1..l2, ∑ σ, kappa g x σ l * η l σ = 0) :
    ∀ σ, ∀ l ∈ Icc l1 l2, kappa g x σ l = 0 := by
  intro σ
  have hc : ContinuousOn (fun l => kappa g x σ l) (Icc l1 l2) := (kappa_cont hU hx hg σ).mono hgood
  have hae := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun l => kappa g x σ l) isOpen_Ioo
    ((hc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) ?_
  · have h1 : (fun l => kappa g x σ l) =ᵐ[volume.restrict (Ioo l1 l2)] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]; exact hae
    have h2 : EqOn (fun l => kappa g x σ l) 0 (Ioo l1 l2) :=
      Measure.eqOn_of_ae_eq h1 (hc.mono Ioo_subset_Icc_self) continuousOn_const
        (by rw [interior_Ioo]; exact subset_closure)
    have h3 : EqOn (fun l => kappa g x σ l) 0 (Icc l1 l2) :=
      h2.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hl.ne])
    exact fun l hl' => h3 hl'
  · intro φ hφ _ hφs
    have h' := h (fun l => φ l • (Pi.single σ (1 : ℝ) : Pt)) (hφ.smul contDiff_const)
      ((tsupport_smul_subset_left _ _).trans hφs)
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
    rw [intervalIntegral.integral_of_le hl.le] at h'
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc l1 l2)]
    · simpa only [smul_eq_mul, mul_comm] using h'
    · intro t ht
      have ht' : t ∉ tsupport φ := fun h'' => ht (Ioo_subset_Ioc_self (hφs h''))
      simp [image_eq_zero_of_notMem_tsupport ht']

/-! ## The arc length: w = 1 gives the unnumbered row after (20c) -/

theorem kappa_arc {l1 l2 : ℝ} (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hx : ContDiff ℝ 2 x) (hl : l1 < l2) (hxU : ∀ l ∈ Icc l1 l2, x l ∈ U)
    (h1 : ∀ l ∈ Icc l1 l2, dsdl g x l = 1) :
    ∀ σ, ∀ l ∈ Icc l1 l2, kappa g x σ l = ∑ μ, g (x l) μ σ * deriv (deriv x) l μ
      + ∑ μ, ∑ ν, pd (fun y => g y μ σ) ν (x l) * deriv x l ν * deriv x l μ
      - 1 / 2 * ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ * deriv x l ν := by
  have hw : ∀ l ∈ Icc l1 l2, 0 < wsq g x l := fun l hl => by
    have := h1 l hl
    unfold dsdl at this
    rw [Real.sqrt_eq_one] at this
    rw [this]; norm_num
  have hgood : Icc l1 l2 ⊆ good g x U := fun l hl => ⟨hxU l hl, hw l hl⟩
  intro σ l hlI
  have hN : HasDerivAt (fun l => ∑ μ, g (x l) μ σ * deriv x l μ)
      (∑ μ, ((∑ ν, deriv x l ν * pd (fun y => g y μ σ) ν (x l)) * deriv x l μ
        + g (x l) μ σ * deriv (deriv x) l μ)) l := by
    apply HasDerivAt.fun_sum; intro μ _
    have hG : HasDerivAt (fun l => g (x l) μ σ) (∑ ν, deriv x l ν * pd (fun y => g y μ σ) ν (x l)) l := by
      have hgd : DifferentiableAt ℝ (fun y => g y μ σ) (x l) :=
        ((hg μ σ).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hxU l hlI))
      have := hgd.hasFDerivAt.comp_hasDerivAt l ((hx.differentiable (by norm_num) l).hasDerivAt)
      rwa [fderiv_apply_sum] at this
    have hdx : HasDerivAt (fun l => deriv x l μ) (deriv (deriv x) l μ) l :=
      hasDerivAt_pi.mp (((deriv_C1 hx).differentiable (by norm_num) l).hasDerivAt) μ
    exact hG.mul hdx
  have hW : HasDerivAt (fun l => dsdl g x l) 0 l := by
    have hd : DifferentiableAt ℝ (fun l => dsdl g x l) l :=
      ((dsdl_C1 hx hg).differentiableOn (by norm_num) l (hgood hlI)).differentiableAt
        ((good_open hU hx hg).mem_nhds (hgood hlI))
    have hw0 : HasDerivWithinAt (fun l => dsdl g x l) 0 (Icc l1 l2) l :=
      (hasDerivWithinAt_const l (Icc l1 l2) (1 : ℝ)).congr (fun y hy => h1 y hy) (h1 l hlI)
    have := (uniqueDiffOn_Icc hl l hlI).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hw0
    rw [← this]; exact hd.hasDerivAt
  have hP : HasDerivAt (fun l' => (∑ μ, g (x l') μ σ * deriv x l' μ) / dsdl g x l') _ l :=
    hN.div hW (by rw [h1 l hlI]; norm_num)
  unfold kappa
  rw [hP.deriv, h1 l hlI]
  have e : ∑ μ, ((∑ ν, deriv x l ν * pd (fun y => g y μ σ) ν (x l)) * deriv x l μ
        + g (x l) μ σ * deriv (deriv x) l μ)
      = ∑ μ, g (x l) μ σ * deriv (deriv x) l μ
        + ∑ μ, ∑ ν, pd (fun y => g y μ σ) ν (x l) * deriv x l ν * deriv x l μ := by
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    exact sum_congr rfl fun μ _ => by rw [Finset.sum_mul]; exact sum_congr rfl fun ν _ => by ring
  rw [e]; norm_num

/-! ## (20) ⟺ (20c) -/

theorem firstVariation {l1 l2 : ℝ} (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hx : ContDiff ℝ 2 x) (hl : l1 ≤ l2)
    (hxU : ∀ l ∈ Icc l1 l2, x l ∈ U) (hw : ∀ l ∈ Icc l1 l2, 0 < wsq g x l)
    (X : ℝ → ℝ → Pt) (hX : ContDiff ℝ 2 (fun p : ℝ × ℝ => X p.1 p.2)) (h0 : X 0 = x)
    (e1 : ∀ ε, X ε l1 = x l1) (e2 : ∀ ε, X ε l2 = x l2) :
    HasDerivAt (fun ε => len g (X ε) l1 l2)
      (-∫ l in l1..l2, ∑ σ, kappa g x σ l * deriv (fun ε => X ε l) 0 σ) 0 := by
  have hgood : Icc l1 l2 ⊆ good g x U := fun l hl => ⟨hxU l hl, hw l hl⟩
  have hA := hasDerivAt_len_family U l1 l2 hU hg hX hl (by rw [h0]; exact hxU) (by rw [h0]; exact hw)
  set D := fderiv ℝ (fun p : ℝ × ℝ => X p.1 p.2) with hD
  set η : ℝ → Pt := fun l => D (0, l) (1, 0) with hη
  have hηC : ContDiff ℝ 1 η :=
    ((fam_D_C1 hX).clm_apply contDiff_const).comp (contDiff_const.prodMk contDiff_id)
  have hηX : ∀ l, HasDerivAt (fun ε => X ε l) (η l) 0 := fun l => fam_hasDerivAt_eps hX 0 l
  have hdη : ∀ l, HasDerivAt (fun ε => deriv (X ε) l) (deriv η l) 0 := by
    intro l
    have hL : (fun ε => deriv (X ε) l) = fun ε => D (ε, l) (0, 1) := by
      funext ε; rw [fam_deriv_lam hX]
    rw [hL, (fam_hasDerivAt_D_lam hX 0 l (1, 0)).deriv, fam_symm hX]
    exact fam_hasDerivAt_D_eps hX 0 l (0, 1)
  have hη1 : η l1 = 0 := by
    have := (hηX l1).deriv
    rw [show (fun ε => X ε l1) = fun _ => x l1 from funext e1, deriv_const] at this
    exact this.symm
  have hη2 : η l2 = 0 := by
    have := (hηX l2).deriv
    rw [show (fun ε => X ε l2) = fun _ => x l2 from funext e2, deriv_const] at this
    exact this.symm
  have hδw : ∀ l ∈ uIcc l1 l2, deriv (fun ε => dsdl g (X ε) l) 0
      = 1 / dsdl g x l * (1 / 2 * ∑ σ, ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ
        * deriv x l ν * η l σ + ∑ μ, ∑ ν, g (x l) μ ν * deriv x l μ * deriv η l ν) := by
    intro l hl'
    rw [uIcc_of_le hl] at hl'
    have hx0 : X 0 l = x l := by rw [h0]
    have hgd : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (X 0 l) := fun μ ν => by
      rw [hx0]; exact ((hg μ ν).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hxU l hl'))
    have hsym : ∀ μ ν, g (X 0 l) μ ν = g (X 0 l) ν μ := fun μ ν => by rw [hx0]; exact hs _ (hxU l hl') μ ν
    have hw0 : 0 < wsq g (X 0) l := by rw [h0]; exact hw l hl'
    rw [(hasDerivAt_dsdl_family X l (η l) (deriv η l) (hηX l) (hdη l) hgd hsym hw0).deriv, h0]
  rw [intervalIntegral.integral_congr hδw, partial_integration hU hg hx hl hgood η hηC hη1 hη2] at hA
  have hδx : ∀ l, deriv (fun ε => X ε l) 0 = η l := fun l => (hηX l).deriv
  simp only [hδx]
  exact hA

theorem stationary_iff_kappa {l1 l2 : ℝ} (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hx : ContDiff ℝ 2 x) (hl : l1 < l2)
    (hxU : ∀ l ∈ Icc l1 l2, x l ∈ U) (hw : ∀ l ∈ Icc l1 l2, 0 < wsq g x l) :
    Stationary g x l1 l2 ↔ ∀ σ, ∀ l ∈ Icc l1 l2, kappa g x σ l = 0 := by
  have hgood : Icc l1 l2 ⊆ good g x U := fun l hl => ⟨hxU l hl, hw l hl⟩
  constructor
  · rintro ⟨-, hst⟩
    apply kappa_eq_zero_of_test hU hg hx hl hgood
    intro η hη hηs
    have hz : ∀ t, t ∉ Ioo l1 l2 → η t = 0 := fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h' => ht (hηs h')
    set X : ℝ → ℝ → Pt := fun ε l => x l + ε • η l with hXdef
    have hη2 : ContDiff ℝ 2 η := by simpa using contDiff_infty.mp hη 2
    have hX : ContDiff ℝ 2 (fun p : ℝ × ℝ => X p.1 p.2) := by simp only [hXdef]; fun_prop
    have e1 : ∀ ε, X ε l1 = x l1 := fun ε => by
      simp [hXdef, hz l1 (fun h' => lt_irrefl _ h'.1)]
    have e2 : ∀ ε, X ε l2 = x l2 := fun ε => by
      simp [hXdef, hz l2 (fun h' => lt_irrefl _ h'.2)]
    have h0 : X 0 = x := by funext l; simp [hXdef]
    have hfv := firstVariation hU hg hs hx hl.le hxU hw X hX h0 e1 e2
    have hu := (hst X hX h0 e1 e2).unique hfv
    have hd : ∀ l, deriv (fun ε => X ε l) 0 = η l := fun l => by
      have : HasDerivAt (fun ε => X ε l) (η l) 0 := by
        convert ((hasDerivAt_id (0 : ℝ)).smul_const (η l)).const_add (x l) using 1 <;> simp [hXdef]
      exact this.deriv
    simp only [hd] at hu
    linarith
  · intro hk
    refine ⟨hx, fun X hX h0 e1 e2 => ?_⟩
    have hfv := firstVariation hU hg hs hx hl.le hxU hw X hX h0 e1 e2
    have hc : EqOn (fun l => ∑ σ, kappa g x σ l * deriv (fun ε => X ε l) 0 σ) (fun _ => (0 : ℝ))
        (uIcc l1 l2) := by
      intro l hl'
      rw [uIcc_of_le hl.le] at hl'
      simp [hk _ l hl']
    have hz : ∫ l in l1..l2, ∑ σ, kappa g x σ l * deriv (fun ε => X ε l) 0 σ = 0 := by
      rw [intervalIntegral.integral_congr hc]; simp
    rwa [hz, neg_zero] at hfv

end Curve

/-! ## (20d), (22), (23) -/

theorem arc_form_eq_bracket (y : Pt) (σ : Fin 4) (u a : Pt) :
    ∑ μ, g y μ σ * a μ + ∑ μ, ∑ ν, pd (fun z => g z μ σ) ν y * u ν * u μ
      - 1 / 2 * ∑ μ, ∑ ν, pd (fun z => g z μ ν) σ y * u μ * u ν
      = ∑ α, g y α σ * a α + ∑ μ, ∑ ν, br g μ ν σ y * u μ * u ν := by
  have hsw : ∑ μ, ∑ ν, pd (fun z => g z ν σ) μ y * u μ * u ν
      = ∑ μ, ∑ ν, pd (fun z => g z μ σ) ν y * u ν * u μ := by
    rw [Finset.sum_comm]
  have h : ∀ μ ν, br g μ ν σ y * u μ * u ν = 1 / 2 * (pd (fun z => g z μ σ) ν y * u ν * u μ)
      + 1 / 2 * (pd (fun z => g z ν σ) μ y * u μ * u ν) - 1 / 2 * (pd (fun z => g z μ ν) σ y * u μ * u ν) := by
    intro μ ν; simp only [br]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsw]; ring

theorem chr23_eq (y : Pt) (hs : ∀ μ ν, g y μ ν = g y ν μ) (μ ν τ : Fin 4) :
    chr23 g μ ν τ y = chr g μ ν τ y := by
  simp only [chr23, chr, gup_apply]
  exact sum_congr rfl fun α _ => by rw [inv_symm (g y) hs]

theorem chr23_sum (y : Pt) (hs : ∀ μ ν, g y μ ν = g y ν μ) (u : Pt) (τ : Fin 4) :
    ∑ μ, ∑ ν, chr23 g μ ν τ y * u μ * u ν = ∑ α, (g y)⁻¹ τ α * ∑ μ, ∑ ν, br g μ ν α y * u μ * u ν := by
  simp only [chr23_eq y hs, chr, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun ν _ => sum_congr rfl fun α _ => by ring

theorem inv_contract' (M : Matrix (Fin 4) (Fin 4) ℝ) (h : M.det ≠ 0) (v : Pt) (τ : Fin 4) :
    ∑ σ, M⁻¹ τ σ * ∑ μ, M σ μ * v μ = v τ := by
  have := congrFun (Matrix.mulVec_mulVec v M⁻¹ M) τ
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec] at this
  simpa [Matrix.mulVec, dotProduct] using this

theorem lower_contract' (M : Matrix (Fin 4) (Fin 4) ℝ) (h : M.det ≠ 0) (b : Pt) (σ : Fin 4) :
    ∑ μ, M σ μ * ∑ α, M⁻¹ μ α * b α = b σ := by
  have := congrFun (Matrix.mulVec_mulVec b M M⁻¹) σ
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec] at this
  simpa [Matrix.mulVec, dotProduct] using this

theorem multiply_gup (y : Pt) (hs : ∀ μ ν, g y μ ν = g y ν μ) (hd : (g y).det ≠ 0) (u a : Pt) :
    (∀ σ, ∑ α, g y α σ * a α + ∑ μ, ∑ ν, br g μ ν σ y * u μ * u ν = 0)
      ↔ ∀ τ, a τ + ∑ μ, ∑ ν, chr23 g μ ν τ y * u μ * u ν = 0 := by
  set B : Pt := fun σ => ∑ μ, ∑ ν, br g μ ν σ y * u μ * u ν with hB
  have hga : ∀ σ, ∑ α, g y α σ * a α = ∑ α, g y σ α * a α := fun σ =>
    sum_congr rfl fun α _ => by rw [hs]
  simp only [chr23_sum y hs u]
  constructor
  · intro h τ
    have h' : ∀ σ, ∑ μ, g y σ μ * a μ = -B σ := fun σ => by
      have := h σ; rw [hga] at this; simp only [hB]; linarith
    have hinv := inv_contract' (g y) hd a τ
    simp only [h'] at hinv
    rw [← hinv]
    simp only [mul_neg, Finset.sum_neg_distrib, hB]; ring
  · intro h σ
    have ha : a = fun τ => -∑ α, (g y)⁻¹ τ α * B α := by
      funext τ; have := h τ; simp only [hB]; linarith
    have hl := lower_contract' (g y) hd B σ
    rw [hga, ha]
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hl]
    simp only [hB]; ring

theorem stationary_iff_geodesic {x : ℝ → Pt} {U : Set Pt} {l1 l2 : ℝ} (hU : IsOpen U)
    (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hdet : ∀ y ∈ U, (g y).det ≠ 0) (hx : ContDiff ℝ 2 x) (hl : l1 < l2)
    (hxU : ∀ l ∈ Icc l1 l2, x l ∈ U) (h1 : ∀ l ∈ Icc l1 l2, dsdl g x l = 1) :
    Stationary g x l1 l2 ↔ ∀ l ∈ Icc l1 l2, ∀ τ,
      deriv (deriv x) l τ + ∑ μ, ∑ ν, chr23 g μ ν τ (x l) * deriv x l μ * deriv x l ν = 0 := by
  have hw : ∀ l ∈ Icc l1 l2, 0 < wsq g x l := fun l hl => by
    have := h1 l hl
    unfold dsdl at this
    rw [Real.sqrt_eq_one] at this
    rw [this]; norm_num
  have hpt : ∀ l ∈ Icc l1 l2, (∀ σ, kappa g x σ l = 0) ↔ ∀ τ,
      deriv (deriv x) l τ + ∑ μ, ∑ ν, chr23 g μ ν τ (x l) * deriv x l μ * deriv x l ν = 0 := by
    intro l hl'
    rw [← multiply_gup (x l) (hs _ (hxU l hl')) (hdet _ (hxU l hl'))]
    refine forall_congr' fun σ => ?_
    rw [kappa_arc hU hg hx hl hxU h1 σ l hl', arc_form_eq_bracket]
  rw [stationary_iff_kappa hU hg hs hx hl hxU hw]
  constructor
  · intro h l hl'; exact (hpt l hl').mp fun σ => h σ l hl'
  · intro h σ l hl'; exact (hpt l hl').mpr (h l hl') σ

/-! ## "Dann wird w = 1" -/

theorem wsq_cont {x : ℝ → Pt} {U : Set Pt} (hgc : ∀ μ ν, ContinuousOn (fun y => g y μ ν) U)
    (hx : ContDiff ℝ 1 x) : ContinuousOn (fun l => wsq g x l) (x ⁻¹' U) := by
  have hd : ∀ i, Continuous fun l => deriv x l i := fun i =>
    (continuous_apply i).comp (hx.continuous_deriv le_rfl)
  simp only [wsq, quad]
  refine continuousOn_finsetSum _ fun σ _ => continuousOn_finsetSum _ fun τ _ => ?_
  exact (((hgc σ τ).comp hx.continuous.continuousOn fun _ hl => hl).mul (hd σ).continuousOn).mul
    (hd τ).continuousOn

theorem dsdl_eq_one_of_arc {x : ℝ → Pt} {U : Set Pt} {l1 l2 : ℝ} (hU : IsOpen U)
    (hgc : ∀ μ ν, ContinuousOn (fun y => g y μ ν) U) (hx : ContDiff ℝ 1 x) (hl : l1 < l2)
    (hxU : ∀ l ∈ Icc l1 l2, x l ∈ U) (hs : ∀ l ∈ Icc l1 l2, len g x l1 l = l - l1) :
    ∀ l ∈ Icc l1 l2, dsdl g x l = 1 := by
  have hO : IsOpen (x ⁻¹' U) := hU.preimage hx.continuous
  have hc : ContinuousOn (fun l => dsdl g x l) (x ⁻¹' U) := (wsq_cont hgc hx).sqrt
  have hsub : Icc l1 l2 ⊆ x ⁻¹' U := fun l hl => hxU l hl
  have hIoo : EqOn (fun l => dsdl g x l) (fun _ => (1 : ℝ)) (Ioo l1 l2) := by
    intro l hl'
    have hlI : l ∈ Icc l1 l2 := Ioo_subset_Icc_self hl'
    have hint : IntervalIntegrable (fun t => dsdl g x t) volume l1 l :=
      ContinuousOn.intervalIntegrable_of_Icc hl'.1.le
        (hc.mono fun t ht => hsub ⟨ht.1, ht.2.trans hlI.2⟩)
    have hF := intervalIntegral.integral_hasDerivAt_right hint
      (hc.stronglyMeasurableAtFilter hO l (hsub hlI)) (hc.continuousAt (hO.mem_nhds (hsub hlI)))
    have hE : (fun u => ∫ t in l1..u, dsdl g x t) =ᶠ[𝓝 l] fun u => u - l1 := by
      filter_upwards [Icc_mem_nhds hl'.1 hl'.2] with u hu
      exact hs u hu
    have h2 : HasDerivAt (fun u => ∫ t in l1..u, dsdl g x t) 1 l :=
      ((hasDerivAt_id l).sub_const l1).congr_of_eventuallyEq hE
    exact hF.unique h2
  have := hIoo.of_subset_closure (hc.mono hsub) continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hl.ne])
  exact fun l hl' => this hl'

/-! ## The first sentence: ds, and so ∫ds, does not depend on the coordinates -/

theorem dsdl_inv (e : Pt → Pt) (g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ → Pt) (l : ℝ)
    (hc : DifferentiableAt ℝ c l) (he : DifferentiableAt ℝ e (c l)) (hd : (jac e (c l)).det ≠ 0)
    (hg' : g' (e (c l)) = Matrix.of (cov2 (jac e (c l)) (g (c l)))) :
    dsdl g' (e ∘ c) l = dsdl g c l := by
  unfold dsdl wsq
  have hJ : (fderiv ℝ e (c l)) (deriv c l) = jac e (c l) *ᵥ deriv c l := by
    rw [← toMatrix'_fderiv e (c l) he, LinearMap.toMatrix'_mulVec]; rfl
  rw [fderiv_comp_deriv l he hc, Function.comp_apply, hg', hJ]
  have : Matrix.of (cov2 (jac e (c l)) (g (c l))) = (jac e (c l))⁻¹ᵀ * g (c l) * (jac e (c l))⁻¹ :=
    cov2_eq' _ _
  rw [this, quad_cov2 _ _ hd]

theorem len_coord_inv (e : Pt → Pt) (g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ → Pt) (l1 l2 : ℝ)
    (h : ∀ l ∈ uIcc l1 l2, DifferentiableAt ℝ c l ∧ DifferentiableAt ℝ e (c l) ∧ (jac e (c l)).det ≠ 0
      ∧ g' (e (c l)) = Matrix.of (cov2 (jac e (c l)) (g (c l)))) :
    len g' (e ∘ c) l1 l2 = len g c l1 l2 :=
  intervalIntegral.integral_congr fun l hl =>
    dsdl_inv e g' c l (h l hl).1 (h l hl).2.1 (h l hl).2.2.1 (h l hl).2.2.2

theorem det_jac_ne (e : Pt ≃ Pt) (he : ContDiff ℝ 2 e) (he' : ContDiff ℝ 2 e.symm) (y : Pt) :
    (jac e y).det ≠ 0 := by
  have hd : DifferentiableAt ℝ e y := he.differentiable (by norm_num) y
  have hd' : DifferentiableAt ℝ e.symm (e y) := he'.differentiable (by norm_num) (e y)
  have hcomp : (fderiv ℝ e.symm (e y)).comp (fderiv ℝ e y) = ContinuousLinearMap.id ℝ Pt := by
    have h1 := hd'.hasFDerivAt.comp y hd.hasFDerivAt
    have hid : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ Pt) y := by
      have : (e.symm ∘ e) = id := funext e.symm_apply_apply
      rw [this]; exact hasFDerivAt_id y
    exact h1.unique hid
  have h2 : LinearMap.det ((fderiv ℝ e.symm (e y) : Pt →ₗ[ℝ] Pt) ∘ₗ (fderiv ℝ e y : Pt →ₗ[ℝ] Pt)) = 1 := by
    have : ((fderiv ℝ e.symm (e y) : Pt →ₗ[ℝ] Pt) ∘ₗ (fderiv ℝ e y : Pt →ₗ[ℝ] Pt)) = LinearMap.id :=
      LinearMap.ext fun v => congrArg (fun L : Pt →L[ℝ] Pt => L v) hcomp
    rw [this, LinearMap.det_id]
  rw [LinearMap.det_comp] at h2
  have h3 : (fderiv ℝ e y).det = LinearMap.det (fderiv ℝ e y : Pt →ₗ[ℝ] Pt) := rfl
  rw [← det_fderiv e y hd, h3]
  intro h0
  rw [h0, mul_zero] at h2
  exact zero_ne_one h2

theorem stationary_coord_inv (e : Pt ≃ Pt) (he : ContDiff ℝ 2 e) (he' : ContDiff ℝ 2 e.symm)
    (g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (hg' : ∀ y, g' (e y) = Matrix.of (cov2 (jac e y) (g y)))
    (x : ℝ → Pt) (l1 l2 : ℝ) :
    Stationary g x l1 l2 ↔ Stationary g' (e ∘ x) l1 l2 := by
  have hlen : ∀ c : ℝ → Pt, Differentiable ℝ c → len g' (e ∘ c) l1 l2 = len g c l1 l2 := fun c hc =>
    len_coord_inv e g' c l1 l2 fun l _ => ⟨hc l, he.differentiable (by norm_num) _,
      det_jac_ne e he he' _, hg' _⟩
  have hsec : ∀ X : ℝ → ℝ → Pt, ContDiff ℝ 2 (fun p : ℝ × ℝ => X p.1 p.2) → ∀ ε,
      Differentiable ℝ (X ε) := fun X hX ε l => (fam_hasDerivAt_lam hX ε l).differentiableAt
  constructor
  · rintro ⟨hx, hst⟩
    refine ⟨he.comp hx, fun X' hX' h0 e1 e2 => ?_⟩
    set X : ℝ → ℝ → Pt := fun ε l => e.symm (X' ε l) with hXd
    have hX : ContDiff ℝ 2 (fun p : ℝ × ℝ => X p.1 p.2) := he'.comp hX'
    have hX0 : X 0 = x := by funext l; simp [hXd, h0]
    have hst' := hst X hX hX0 (fun ε => by simp [hXd, e1]) (fun ε => by simp [hXd, e2])
    have hfun : (fun ε => len g' (X' ε) l1 l2) = fun ε => len g (X ε) l1 l2 := by
      funext ε
      have : X' ε = e ∘ X ε := by funext l; simp [hXd]
      rw [this, hlen _ (hsec X hX ε)]
    rw [hfun]; exact hst'
  · rintro ⟨hx, hst⟩
    have hx' : ContDiff ℝ 2 x := by
      have : x = e.symm ∘ (e ∘ x) := by funext l; simp
      rw [this]; exact he'.comp hx
    refine ⟨hx', fun X hX h0 e1 e2 => ?_⟩
    set X' : ℝ → ℝ → Pt := fun ε l => e (X ε l) with hXd
    have hX' : ContDiff ℝ 2 (fun p : ℝ × ℝ => X' p.1 p.2) := he.comp hX
    have hX0 : X' 0 = e ∘ x := by funext l; simp [hXd, h0]
    have hst' := hst X' hX' hX0 (fun ε => by simp [hXd, e1]) (fun ε => by simp [hXd, e2])
    have hfun : (fun ε => len g (X ε) l1 l2) = fun ε => len g' (X' ε) l1 l2 := by
      funext ε
      have : X' ε = e ∘ X ε := rfl
      rw [this, hlen _ (hsec X hX ε)]
    rw [hfun]; exact hst'

/-! ## The parameter is free: reparametrization -/

theorem deriv_comp' (x : ℝ → Pt) (φ : ℝ → ℝ) {t : ℝ} (hx : DifferentiableAt ℝ x (φ t))
    (hφ : DifferentiableAt ℝ φ t) : deriv (x ∘ φ) t = deriv φ t • deriv x (φ t) :=
  (hx.hasDerivAt.scomp t hφ.hasDerivAt).deriv

theorem quad_smul (G : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) (v : Pt) :
    quad G (a • v) = a ^ 2 * quad G v := by
  simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by ring

/-- ds = w dλ does not depend on the parameter: w of x ∘ φ is |φ′| times w of x (any g). -/
theorem dsdl_comp (x : ℝ → Pt) (φ : ℝ → ℝ) {t : ℝ} (hx : DifferentiableAt ℝ x (φ t))
    (hφ : DifferentiableAt ℝ φ t) : dsdl g (x ∘ φ) t = |deriv φ t| * dsdl g x (φ t) := by
  unfold dsdl wsq
  rw [deriv_comp' x φ hx hφ, Function.comp_apply, quad_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

theorem pmom_comp (x : ℝ → Pt) (φ : ℝ → ℝ) (σ : Fin 4) {t : ℝ} (hx : DifferentiableAt ℝ x (φ t))
    (hφ : DifferentiableAt ℝ φ t) (hpos : 0 < deriv φ t) :
    (∑ μ, g ((x ∘ φ) t) μ σ * deriv (x ∘ φ) t μ) / dsdl g (x ∘ φ) t
      = (∑ μ, g (x (φ t)) μ σ * deriv x (φ t) μ) / dsdl g x (φ t) := by
  rw [dsdl_comp x φ hx hφ, deriv_comp' x φ hx hφ, abs_of_pos hpos, Function.comp_apply]
  have : ∑ μ, g (x (φ t)) μ σ * (deriv φ t • deriv x (φ t)) μ
      = deriv φ t * ∑ μ, g (x (φ t)) μ σ * deriv x (φ t) μ := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun μ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [this, mul_div_mul_left _ _ hpos.ne']

theorem kappa_comp {x : ℝ → Pt} {U : Set Pt} (φ : ℝ → ℝ) (t : ℝ) (hU : IsOpen U)
    (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hx : ContDiff ℝ 2 x) (hφ : ContDiff ℝ 1 φ)
    (hpos : 0 < deriv φ t) (hxU : x (φ t) ∈ U) (hw : 0 < wsq g x (φ t)) (σ : Fin 4) :
    kappa g (x ∘ φ) σ t = deriv φ t * kappa g x σ (φ t) := by
  have hxd : ∀ l, DifferentiableAt ℝ x l := fun l => hx.differentiable (by norm_num) l
  have hφd : ∀ s, DifferentiableAt ℝ φ s := fun s => hφ.differentiable (by norm_num) s
  have hev : ∀ᶠ s in 𝓝 t, 0 < deriv φ s :=
    continuousAt_const.eventually_lt (hφ.continuous_deriv le_rfl).continuousAt hpos
  unfold kappa
  set P : ℝ → ℝ := fun l => (∑ μ, g (x l) μ σ * deriv x l μ) / dsdl g x l with hP
  have hE : (fun s => (∑ μ, g ((x ∘ φ) s) μ σ * deriv (x ∘ φ) s μ) / dsdl g (x ∘ φ) s) =ᶠ[𝓝 t] P ∘ φ := by
    filter_upwards [hev] with s hs
    exact pmom_comp x φ σ (hxd _) (hφd s) hs
  have hPd : HasDerivAt P (deriv P (φ t)) (φ t) := pmom_hasDerivAt hU hx hg σ ⟨hxU, hw⟩
  have hc : HasDerivAt (P ∘ φ) (deriv P (φ t) * deriv φ t) t := hPd.comp t (hφd t).hasDerivAt
  rw [hE.deriv_eq, hc.deriv, dsdl_comp x φ (hxd _) (hφd t), abs_of_pos hpos,
    deriv_comp' x φ (hxd _) (hφd t)]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  have hD : 0 < dsdl g x (φ t) := Real.sqrt_pos.mpr hw
  have hS : ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x (φ t)) * (deriv φ t * deriv x (φ t) μ)
        * (deriv φ t * deriv x (φ t) ν)
      = deriv φ t ^ 2 * ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x (φ t)) * deriv x (φ t) μ * deriv x (φ t) ν := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun μ _ => by rw [Finset.mul_sum]; exact sum_congr rfl fun ν _ => by ring
  rw [hS]
  field_simp

theorem reparam_maps {φ : ℝ → ℝ} {l1 l2 t1 t2 : ℝ} (hφ : ContDiff ℝ 1 φ) (ht : t1 < t2)
    (hpos : ∀ t ∈ Icc t1 t2, 0 < deriv φ t) (h1 : φ t1 = l1) (h2 : φ t2 = l2) :
    (∀ t ∈ Icc t1 t2, φ t ∈ Icc l1 l2) ∧ ∀ l ∈ Icc l1 l2, ∃ t ∈ Icc t1 t2, φ t = l := by
  have hmono : StrictMonoOn φ (Icc t1 t2) := strictMonoOn_of_deriv_pos (convex_Icc t1 t2)
    hφ.continuous.continuousOn fun t ht' => hpos t (interior_subset ht')
  refine ⟨fun t ht' => ⟨?_, ?_⟩, fun l hl' => ?_⟩
  · rw [← h1]; exact hmono.monotoneOn ⟨le_rfl, ht.le⟩ ht' ht'.1
  · rw [← h2]; exact hmono.monotoneOn ht' ⟨ht.le, le_rfl⟩ ht'.2
  · exact intermediate_value_Icc ht.le hφ.continuous.continuousOn (by rw [h1, h2]; exact hl')

theorem stationary_comp {x : ℝ → Pt} {U : Set Pt} {l1 l2 t1 t2 : ℝ} (φ : ℝ → ℝ) (hU : IsOpen U)
    (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hx : ContDiff ℝ 2 x) (hl : l1 < l2) (hxU : ∀ l ∈ Icc l1 l2, x l ∈ U)
    (hw : ∀ l ∈ Icc l1 l2, 0 < wsq g x l) (hφ : ContDiff ℝ 2 φ) (ht : t1 < t2)
    (hpos : ∀ t ∈ Icc t1 t2, 0 < deriv φ t) (h1 : φ t1 = l1) (h2 : φ t2 = l2) :
    Stationary g x l1 l2 ↔ Stationary g (x ∘ φ) t1 t2 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  obtain ⟨hmaps, honto⟩ := reparam_maps hφ1 ht hpos h1 h2
  have hxd : ∀ l, DifferentiableAt ℝ x l := fun l => hx.differentiable (by norm_num) l
  have hwφ : ∀ t ∈ Icc t1 t2, 0 < wsq g (x ∘ φ) t := fun t ht' => by
    unfold wsq
    rw [deriv_comp' x φ (hxd _) (hφ1.differentiable (by norm_num) t), Function.comp_apply, quad_smul]
    exact mul_pos (pow_pos (hpos t ht') 2) (hw _ (hmaps t ht'))
  rw [stationary_iff_kappa hU hg hs hx hl hxU hw, stationary_iff_kappa hU hg hs (hx.comp hφ) ht (fun t ht' => hxU _ (hmaps t ht')) hwφ]
  constructor
  · intro hk σ t ht'
    rw [kappa_comp φ t hU hg hx hφ1 (hpos t ht') (hxU _ (hmaps t ht')) (hw _ (hmaps t ht')),
      hk σ _ (hmaps t ht'), mul_zero]
  · intro hk σ l hl'
    obtain ⟨t, ht', rfl⟩ := honto l hl'
    have := hk σ t ht'
    rw [kappa_comp φ t hU hg hx hφ1 (hpos t ht') (hxU _ hl') (hw _ hl')] at this
    exact (mul_eq_zero.mp this).resolve_left (hpos t ht').ne'

/-! ## The arc length exists ("so können wir als Parameter λ die … Bogenlänge s wählen") -/

theorem arc_exists {x : ℝ → Pt} {U : Set Pt} {l1 l2 : ℝ} (hU : IsOpen U)
    (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hx : ContDiff ℝ 2 x) (hl : l1 < l2)
    (hxU : ∀ l ∈ Icc l1 l2, x l ∈ U) (hw : ∀ l ∈ Icc l1 l2, 0 < wsq g x l) :
    ∃ φ : ℝ → ℝ, ∃ L, 0 < L ∧ ContDiff ℝ 2 φ ∧ StrictMono φ ∧ (∀ t, 0 < deriv φ t) ∧ φ 0 = l1
      ∧ φ L = l2 ∧ ∀ t ∈ Icc 0 L, dsdl g (x ∘ φ) t = 1 ∧ len g (x ∘ φ) 0 t = t := by
  set G := good g x U with hG
  have hGo : IsOpen G := good_open hU hx hg
  have hIG : Icc l1 l2 ⊆ G := fun l hl' => ⟨hxU l hl', hw l hl'⟩
  obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.mp hGo l1 (hIG ⟨le_rfl, hl.le⟩)
  obtain ⟨ε2, hε2, hb2⟩ := Metric.isOpen_iff.mp hGo l2 (hIG ⟨hl.le, le_rfl⟩)
  set η := min ε1 ε2 / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < ε1 := by have := min_le_left ε1 ε2; linarith
  have hη2 : η < ε2 := by have := min_le_right ε1 ε2; linarith
  have hK : Icc (l1 - η) (l2 + η) ⊆ G := by
    rintro t ⟨ha, hb⟩
    by_cases h1 : t < l1
    · apply hb1; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    by_cases h2 : l2 < t
    · apply hb2; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    exact hIG ⟨not_lt.mp h1, not_lt.mp h2⟩
  set v : ℝ → ℝ := fun l => dsdl g x l with hv
  have hvC : ContDiffOn ℝ 1 v G := dsdl_C1 hx hg
  obtain ⟨l0, hl0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith))
    (hvC.continuousOn.mono hK)
  set m := v l0 with hmdef
  have hm : 0 < m := dsdl_pos (hK hl0)
  have hvm : ∀ l ∈ Icc (l1 - η) (l2 + η), m ≤ v l := fun l hl' => hmin hl'
  -- a smooth bump: 1 on [l1, l2], 0 off (l1 - η, l2 + η)
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition ((t - (l1 - η)) / η)
    * Real.smoothTransition ((l2 + η - t) / η) with hρ
  have hT : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hρC : ContDiff ℝ 1 ρ :=
    (hT.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ => (t - (l1 - η)) / η)).mul
      (hT.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ => (l2 + η - t) / η))
  have hρ1 : ∀ t ∈ Icc l1 l2, ρ t = 1 := by
    intro t ht'
    simp only [hρ]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
    · rw [le_div_iff₀ hη0]; linarith [ht'.2]
    · rw [le_div_iff₀ hη0]; linarith [ht'.1]
  have hρ0 : ∀ t, t ∉ Ioo (l1 - η) (l2 + η) → ρ t = 0 := by
    intro t ht'
    simp only [Set.mem_Ioo, not_and_or, not_lt] at ht'
    simp only [hρ]
    rcases ht' with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη0.le),
        zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (l2 + η - t) / η)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hη0.le), mul_zero]
  have hρnn : ∀ t, 0 ≤ ρ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  -- the modified speed V: v on [l1, l2], at least m everywhere, C¹ on ℝ
  set V : ℝ → ℝ := fun t => ρ t * v t + (1 - ρ t) * m with hV
  have hVC : ContDiff ℝ 1 V := by
    rw [contDiff_iff_contDiffAt]; intro t
    by_cases ht : t ∈ G
    · have hvt : ContDiffAt ℝ 1 v t := hvC.contDiffAt (hGo.mem_nhds ht)
      exact (hρC.contDiffAt.mul hvt).add ((contDiffAt_const.sub hρC.contDiffAt).mul contDiffAt_const)
    · have hto : t ∉ Icc (l1 - η) (l2 + η) := fun h => ht (hK h)
      have hev : V =ᶠ[𝓝 t] fun _ => m := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hto] with s hs
        simp only [hV, hρ0 s (fun h => hs (Ioo_subset_Icc_self h))]; ring
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hVm : ∀ t, m ≤ V t := by
    intro t
    by_cases ht : t ∈ Icc (l1 - η) (l2 + η)
    · have := mul_nonneg (hρnn t) (sub_nonneg.mpr (hvm t ht))
      simp only [hV]; nlinarith
    · simp only [hV, hρ0 t (fun h => ht (Ioo_subset_Icc_self h))]; linarith
  have hVpos : ∀ t, 0 < V t := fun t => hm.trans_le (hVm t)
  have hVv : ∀ t ∈ Icc l1 l2, V t = v t := fun t ht' => by simp only [hV, hρ1 t ht']; ring
  -- S = ∫ V: a C² bijection of ℝ
  set S : ℝ → ℝ := fun l => ∫ s in l1..l, V s with hS
  have hSd : ∀ l, HasDerivAt S (V l) l := fun l =>
    (hVC.continuous.integral_hasStrictDerivAt l1 l).hasDerivAt
  have hSdiff : Differentiable ℝ S := fun l => (hSd l).differentiableAt
  have hSderiv : deriv S = V := funext fun l => (hSd l).deriv
  have hSC : ContDiff ℝ 2 S := by
    have h : ContDiff ℝ (1 + 1) S := contDiff_succ_iff_deriv.mpr ⟨hSdiff, by simp, by rw [hSderiv]; exact hVC⟩
    norm_num at h; exact h
  have hSmono : StrictMono S := strictMono_of_deriv_pos fun l => by rw [hSderiv]; exact hVpos l
  have hFd : ∀ l, HasDerivAt (fun l => S l - m * l) (V l - m * 1) l := fun l =>
    (hSd l).sub ((hasDerivAt_id' l).const_mul m)
  have hF : Monotone fun l => S l - m * l :=
    monotone_of_deriv_nonneg (fun l => (hFd l).differentiableAt)
      fun l => by rw [(hFd l).deriv]; linarith [hVm l]
  have htop : Tendsto S atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    refine ⟨max 0 ((b - S 0) / m), fun a ha => ?_⟩
    have h0 : S 0 - m * 0 ≤ S a - m * a := hF (le_trans (le_max_left _ _) ha)
    have h1 : (b - S 0) / m ≤ a := le_trans (le_max_right _ _) ha
    rw [div_le_iff₀ hm] at h1
    nlinarith
  have hbot : Tendsto S atBot atBot := by
    rw [tendsto_atBot_atBot]; intro b
    refine ⟨min 0 ((b - S 0) / m), fun a ha => ?_⟩
    have h0 : S a - m * a ≤ S 0 - m * 0 := hF (le_trans ha (min_le_left _ _))
    have h1 : a ≤ (b - S 0) / m := le_trans ha (min_le_right _ _)
    rw [le_div_iff₀ hm] at h1
    nlinarith
  have hsurj : Function.Surjective S := hSdiff.continuous.surjective htop hbot
  set e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective S hSmono hsurj).toHomeomorph with he
  have heS : (e : ℝ → ℝ) = S := rfl
  set φ : ℝ → ℝ := ⇑e.symm with hφdef
  have hφC : ContDiff ℝ 2 φ :=
    e.contDiff_symm_deriv (f' := V) (fun t => (hVpos t).ne') (fun t => by rw [heS]; exact hSd t)
      (by rw [heS]; exact hSC)
  have hSφ : ∀ t, S (φ t) = t := fun t => by rw [← heS]; exact e.apply_symm_apply t
  have hφS : ∀ l, φ (S l) = l := fun l => by rw [← heS]; exact e.symm_apply_apply l
  have hφd : ∀ t, HasDerivAt φ (V (φ t))⁻¹ t := fun t =>
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hSd (φ t)) (hVpos _).ne'
      (Eventually.of_forall hSφ)
  have hφmono : StrictMono φ := by
    intro a b hab
    by_contra h
    push Not at h
    have := hSmono.monotone h
    rw [hSφ, hSφ] at this
    linarith
  have hS1 : S l1 = 0 := intervalIntegral.integral_same
  have hφ0 : φ 0 = l1 := by rw [← hS1, hφS]
  have hφL : φ (S l2) = l2 := hφS l2
  have hφin : ∀ t ∈ Icc 0 (S l2), φ t ∈ Icc l1 l2 := fun t ht' =>
    ⟨hφ0 ▸ hφmono.monotone ht'.1, hφL ▸ hφmono.monotone ht'.2⟩
  have hxd : ∀ l, DifferentiableAt ℝ x l := fun l => hx.differentiable (by norm_num) l
  have hd1 : ∀ s ∈ Icc 0 (S l2), dsdl g (x ∘ φ) s = 1 := fun s hs => by
    rw [dsdl_comp x φ (hxd _) (hφd s).differentiableAt, (hφd s).deriv,
      abs_of_pos (inv_pos.mpr (hVpos _)), hVv _ (hφin s hs)]
    exact inv_mul_cancel₀ (dsdl_pos (hIG (hφin s hs))).ne'
  refine ⟨φ, S l2, by rw [← hS1]; exact hSmono hl, hφC, hφmono,
    fun t => by rw [(hφd t).deriv]; exact inv_pos.mpr (hVpos _), hφ0, hφL, fun t ht' => ⟨hd1 t ht', ?_⟩⟩
  unfold len
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => hd1 s ?_]
  · simp
  · rw [uIcc_of_le ht'.1] at hs
    exact ⟨hs.1, hs.2.trans ht'.2⟩

/-- A timelike curve is a geodesic iff, in its arc length, it satisfies (22). -/
theorem stationary_iff_geodesic_arc {x : ℝ → Pt} {U : Set Pt} {l1 l2 L : ℝ} (φ : ℝ → ℝ) (hU : IsOpen U)
    (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hdet : ∀ y ∈ U, (g y).det ≠ 0) (hx : ContDiff ℝ 2 x) (hl : l1 < l2)
    (hxU : ∀ l ∈ Icc l1 l2, x l ∈ U)
    (hφ : ContDiff ℝ 2 φ) (hL : 0 < L) (hpos : ∀ t ∈ Icc 0 L, 0 < deriv φ t) (h1 : φ 0 = l1)
    (h2 : φ L = l2) (harc : ∀ t ∈ Icc 0 L, dsdl g (x ∘ φ) t = 1) :
    Stationary g x l1 l2 ↔ ∀ t ∈ Icc 0 L, ∀ τ, deriv (deriv (x ∘ φ)) t τ
      + ∑ μ, ∑ ν, chr23 g μ ν τ ((x ∘ φ) t) * deriv (x ∘ φ) t μ * deriv (x ∘ φ) t ν = 0 := by
  obtain ⟨hmaps, honto⟩ := reparam_maps (hφ.of_le (by norm_num)) hL hpos h1 h2
  have hw : ∀ l ∈ Icc l1 l2, 0 < wsq g x l := by
    intro l hl'
    obtain ⟨t, ht, rfl⟩ := honto l hl'
    have h := harc t ht
    unfold dsdl at h
    rw [Real.sqrt_eq_one] at h
    unfold wsq at h
    rw [deriv_comp' x φ (hx.differentiable (by norm_num) _) (hφ.differentiable (by norm_num) t),
      Function.comp_apply, quad_smul] at h
    unfold wsq
    nlinarith [sq_nonneg (deriv φ t)]
  rw [stationary_comp φ hU hg hs hx hl hxU hw hφ hL hpos h1 h2]
  exact stationary_iff_geodesic hU hg hs hdet (hx.comp hφ) hL (fun t ht => hxU _ (hmaps t ht)) harc

/-! ## A null line: "nicht ds = 0" is needed from (20a) on -/

theorem eqNullNotStationary : EqNullNotStationary := by
  set v : Pt := ![1, 0, 0, 1] with hv
  set e4 : Pt := ![0, 0, 0, 1] with he4
  have hdx : ∀ l, HasDerivAt nullLine v l := fun l => by
    have := (hasDerivAt_id' l).smul_const v
    rwa [one_smul] at this
  have hdx' : deriv nullLine = fun _ => v := funext fun l => (hdx l).deriv
  have hw0 : ∀ l, wsq flatMetric nullLine l = 0 := fun l => by
    simp [wsq, hdx', quad, Fin.sum_univ_four, flatMetric, hv, Matrix.diagonal_apply]
  have hdX : ∀ ε l, deriv (nullFamily ε) l = v + (ε * (1 - 2 * l)) • e4 := fun ε l => by
    have h : HasDerivAt (fun y => nullLine y + (ε * (y * (1 - y))) • e4) (v + (ε * (1 - 2 * l)) • e4) l := by
      convert (hdx l).add ((((hasDerivAt_id' l).mul ((hasDerivAt_const l (1 : ℝ)).sub
        (hasDerivAt_id' l))).const_mul ε).smul_const e4) using 1
      congr 2; simp only [Pi.sub_apply]; ring
    exact h.deriv
  have hwX : ∀ ε l, wsq flatMetric (nullFamily ε) l = 2 * (ε * (1 - 2 * l)) + (ε * (1 - 2 * l)) ^ 2 :=
    fun ε l => by
      simp [wsq, hdX, quad, Fin.sum_univ_four, flatMetric, hv, he4, Matrix.diagonal_apply]; ring
  have hlenX : ∀ ε, 0 < ε → Real.sqrt ε / 4 ≤ len flatMetric (nullFamily ε) 0 1 := by
    intro ε hε
    have hfun : (fun l => dsdl flatMetric (nullFamily ε) l)
        = fun l => Real.sqrt (2 * (ε * (1 - 2 * l)) + (ε * (1 - 2 * l)) ^ 2) := by
      funext l; simp only [dsdl, hwX]
    have hc : Continuous fun l => dsdl flatMetric (nullFamily ε) l := by rw [hfun]; fun_prop
    unfold len
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 4) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have hA : ∫ l in (0 : ℝ)..1 / 4, Real.sqrt ε ≤ ∫ l in (0 : ℝ)..1 / 4, dsdl flatMetric (nullFamily ε) l := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hc.intervalIntegrable _ _)
      intro l hl'
      rw [congrFun hfun l]
      apply Real.sqrt_le_sqrt
      nlinarith [hl'.1, hl'.2, sq_nonneg (ε * (1 - 2 * l))]
    have hB : 0 ≤ ∫ l in (1 / 4 : ℝ)..1, dsdl flatMetric (nullFamily ε) l :=
      intervalIntegral.integral_nonneg (by norm_num) fun l _ => Real.sqrt_nonneg _
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hA
    linarith
  refine ⟨hw0, ?_, hlenX, ?_⟩
  · intro l τ
    have hpd : ∀ μ ν σ y, pd (fun z => flatMetric z μ ν) σ y = 0 := fun μ ν σ y => by simp [pd, flatMetric]
    simp [hdx', chr23, br, hpd]
  · rintro ⟨-, hst⟩
    have hXC : ContDiff ℝ 2 (fun p : ℝ × ℝ => nullFamily p.1 p.2) := by
      simp only [nullFamily, nullLine]; fun_prop
    have h0 : nullFamily 0 = nullLine := by funext l; simp [nullFamily]
    have e1 : ∀ ε, nullFamily ε 0 = nullLine 0 := fun ε => by simp [nullFamily]
    have e2 : ∀ ε, nullFamily ε 1 = nullLine 1 := fun ε => by simp [nullFamily]
    have hd := hst nullFamily hXC h0 e1 e2
    have hlen0 : len flatMetric (nullFamily 0) 0 1 = 0 := by
      rw [h0]; unfold len dsdl; simp [hw0]
    have ho := (hasDerivAt_iff_isLittleO.mp hd).def (by norm_num : (0 : ℝ) < 1)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ho
    set ε := min (δ / 2) (1 / 32) with hεd
    have hε : 0 < ε := by positivity
    have hεδ : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      have := min_le_left (δ / 2) (1 / 32); linarith
    have hb := hball hεδ
    simp only [hlen0, sub_zero, smul_zero, Real.norm_eq_abs, one_mul] at hb
    have hlow := hlenX ε hε
    have hup : len flatMetric (nullFamily ε) 0 1 ≤ ε := (le_abs_self _).trans (hb.trans (abs_of_pos hε).le)
    have hε32 : ε ≤ 1 / 32 := min_le_right _ _
    have hs := Real.sq_sqrt hε.le
    have hsp := Real.sqrt_pos.mpr hε
    nlinarith

/-! ## The statements -/

theorem eqDeltaW : EqDeltaW := fun _ X l dx dv h1 h2 hg hs hw =>
  hasDerivAt_dsdl_family X l dx dv h1 h2 hg hs hw

theorem eqDeltaComm : EqDeltaComm := fun _ hX l ν => deltaComm hX l ν

theorem eq20a : Eq20a := fun _ U _ l1 l2 hU hg hX hl hXU hw => hasDerivAt_len_family U l1 l2 hU hg hX hl hXU hw

theorem eq20b : Eq20b := fun _ _ _ _ _ hU hg hx hl hxU hw η hη h1 h2 =>
  partial_integration hU hg hx hl (fun l hl' => ⟨hxU l hl', hw l hl'⟩) η hη h1 h2

theorem eq20c : Eq20c := fun _ _ _ _ _ hU hg hx hl hxU hw h =>
  kappa_eq_zero_of_test hU hg hx hl (fun l hl' => ⟨hxU l hl', hw l hl'⟩) h

theorem eq20 : Eq20 := fun _ _ _ _ _ hU hg hs hx hl hxU hw => stationary_iff_kappa hU hg hs hx hl hxU hw

theorem eqW1 : EqW1 := fun _ _ _ _ _ hU hgc hx hl hxU hs => dsdl_eq_one_of_arc hU hgc hx hl hxU hs

theorem eqReparam : EqReparam := ⟨fun _ x φ _ hx hφ => dsdl_comp x φ hx hφ,
  fun _ _ _ φ t hU hg hx hφ hpos hxU hw σ => kappa_comp φ t hU hg hx hφ hpos hxU hw σ⟩

theorem eqReparamStationary : EqReparamStationary := fun _ _ _ _ _ _ _ φ hU hg hs hx hl hxU hw hφ ht hpos h1 h2 =>
  stationary_comp φ hU hg hs hx hl hxU hw hφ ht hpos h1 h2

theorem eqArcExists : EqArcExists := fun _ _ _ _ _ hU hg hx hl hxU hw => arc_exists hU hg hx hl hxU hw

theorem eqArcKappa : EqArcKappa := fun _ _ _ _ _ hU hg hx hl hxU h1 => kappa_arc hU hg hx hl hxU h1

theorem eq20d : Eq20d := fun _ y σ u a => arc_form_eq_bracket y σ u a

theorem eq22 : Eq22 := fun _ y hs hd u a => multiply_gup y hs hd u a

theorem eqChr23 : EqChr23 := fun _ y hs μ ν τ => chr23_eq y hs μ ν τ

theorem eqGeodesic : EqGeodesic := fun _ _ _ _ _ hU hg hs hdet hx hl hxU h1 =>
  stationary_iff_geodesic hU hg hs hdet hx hl hxU h1

theorem eqGeodesicArc : EqGeodesicArc := fun _ _ _ _ _ _ φ hU hg hs hdet hx hl hxU hφ hL hpos h1 h2 harc =>
  stationary_iff_geodesic_arc φ hU hg hs hdet hx hl hxU hφ hL hpos h1 h2 harc

theorem eqLenInv : EqLenInv := fun _ g' e c l1 l2 h => len_coord_inv e g' c l1 l2 h

theorem eqCoordInv : EqCoordInv := fun _ g' e he he' hg' x l1 l2 => stationary_coord_inv e he he' g' hg' x l1 l2

/-! ## Further named lemmas -/

/-- `Stationary` is not empty: in the constant field (4) the straight line λ ↦ λ e₄ (x₄ = λ, the other coordinates 0)
is stationary between any λ₁ < λ₂; on it w = 1 and every κ_σ is 0. -/
theorem flat_line_stationary {l1 l2 : ℝ} (hl : l1 < l2) :
    Stationary flatMetric (fun l => l • ![0, 0, 0, 1]) l1 l2 := by
  set e4 : Pt := ![0, 0, 0, 1] with he4
  have hdx : ∀ l, HasDerivAt (fun l : ℝ => l • e4) e4 l := fun l => by
    have := (hasDerivAt_id' l).smul_const e4
    rwa [one_smul] at this
  have hdx' : deriv (fun l : ℝ => l • e4) = fun _ => e4 := funext fun l => (hdx l).deriv
  have hw : ∀ l, wsq flatMetric (fun l : ℝ => l • e4) l = 1 := fun l => by
    unfold wsq
    rw [hdx']
    simp [quad, Fin.sum_univ_four, flatMetric, he4, Matrix.diagonal_apply]
  have hpd : ∀ μ ν σ y, pd (fun z => flatMetric z μ ν) σ y = 0 := fun μ ν σ y => by simp [pd, flatMetric]
  have hsym : ∀ y ∈ (univ : Set Pt), ∀ μ ν, flatMetric y μ ν = flatMetric y ν μ := by
    intro y _ μ ν
    rcases eq_or_ne μ ν with rfl | h
    · rfl
    · simp [flatMetric, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h.symm]
  have hgC : ∀ μ ν, ContDiffOn ℝ 1 (fun y => flatMetric y μ ν) univ := fun μ ν => by
    simp only [flatMetric]; exact contDiffOn_const
  refine (stationary_iff_kappa (g := flatMetric) (x := fun l : ℝ => l • e4) isOpen_univ hgC hsym (by fun_prop) hl
    (fun _ _ => mem_univ _) (fun l _ => by rw [hw]; norm_num)).mpr ?_
  intro σ l _
  unfold kappa
  simp only [hdx', dsdl, hw, hpd, Real.sqrt_one, div_one, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
  simp [flatMetric]

/-! ## Further lemmas -/

/-- `Eq22` without the symmetry of g: with {μν, τ} of (23) built from `gup`, whose (τ, α) entry is the (α, τ) entry of
g⁻¹, the four (20d) and the four (22) are equivalent wherever det g ≠ 0. -/
theorem multiply_gup_det (y : Pt) (hd : (g y).det ≠ 0) (u a : Pt) :
    (∀ σ, ∑ α, g y α σ * a α + ∑ μ, ∑ ν, br g μ ν σ y * u μ * u ν = 0)
      ↔ ∀ τ, a τ + ∑ μ, ∑ ν, chr23 g μ ν τ y * u μ * u ν = 0 := by
  set B : Pt := fun σ => ∑ μ, ∑ ν, br g μ ν σ y * u μ * u ν with hB
  have hT : (g y)ᵀ.det ≠ 0 := by rwa [det_transpose]
  have hc : ∀ τ, ∑ μ, ∑ ν, chr23 g μ ν τ y * u μ * u ν = ∑ α, (g y)ᵀ⁻¹ τ α * B α := by
    intro τ
    simp only [chr23, gup_apply, ← transpose_nonsing_inv, transpose_apply, hB, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun ν _ => sum_congr rfl fun α _ => by ring
  have hga : ∀ σ, ∑ α, g y α σ * a α = ∑ α, (g y)ᵀ σ α * a α := fun σ =>
    sum_congr rfl fun α _ => by rw [transpose_apply]
  simp only [hc]
  constructor
  · intro h τ
    have h' : ∀ σ, ∑ μ, (g y)ᵀ σ μ * a μ = -B σ := fun σ => by
      have := h σ; rw [hga] at this; simp only [hB]; linarith
    have hinv := inv_contract' (g y)ᵀ hT a τ
    simp only [h'] at hinv
    rw [← hinv]
    simp only [mul_neg, Finset.sum_neg_distrib]; ring
  · intro h σ
    have ha : a = fun τ => -∑ α, (g y)ᵀ⁻¹ τ α * B α := by
      funext τ; have := h τ; linarith
    have hl := lower_contract' (g y)ᵀ hT B σ
    rw [hga, ha]
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hl]
    simp only [hB]; ring

/-- Where w² ≤ 0 on every curve (here g = −1 at every point) the real root is 0, ∫ds is 0 along every curve, and every
C² curve is `Stationary`. The hypothesis w² > 0 of `Eq20` is needed. -/
theorem stationary_of_wsq_nonpos (x : ℝ → Pt) (hx : ContDiff ℝ 2 x) (l1 l2 : ℝ) :
    Stationary (fun _ => -1) x l1 l2 := by
  refine ⟨hx, fun X _ _ _ _ => ?_⟩
  have h0 : ∀ ε, len (fun _ => -1) (X ε) l1 l2 = 0 := by
    intro ε
    have hz : ∀ l, dsdl (fun _ => (-1 : Matrix (Fin 4) (Fin 4) ℝ)) (X ε) l = 0 := by
      intro l
      apply Real.sqrt_eq_zero'.mpr
      simp only [wsq, quad, Matrix.neg_apply, Matrix.one_apply, Fin.sum_univ_four]
      simp
      nlinarith [sq_nonneg (deriv (X ε) l 0), sq_nonneg (deriv (X ε) l 1), sq_nonneg (deriv (X ε) l 2),
        sq_nonneg (deriv (X ε) l 3)]
    simp [len, hz]
  simp only [h0]
  exact hasDerivAt_const _ _

/-- `EqDeltaW` fails without the symmetry of g at the point. For the constant field G = [[1, 1], [−1, 1]] ⊕ 1 ⊕ 1 and
the family ε, λ ↦ λ(e₁ + ε e₂) at λ = 0, w = √(1 + ε²) has derivative 0 at ε = 0, while the δw expression gives G₁₂
= 1. -/
theorem deltaW_needs_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (X : ℝ → ℝ → Pt) (l : ℝ) (dx dv : Pt),
    HasDerivAt (fun ε => X ε l) dx 0 → HasDerivAt (fun ε => deriv (X ε) l) dv 0 →
    (∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (X 0 l)) → 0 < wsq g (X 0) l →
    HasDerivAt (fun ε => dsdl g (X ε) l)
      (1 / dsdl g (X 0) l * (1 / 2 * ∑ σ, ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (X 0 l) * deriv (X 0) l μ
          * deriv (X 0) l ν * dx σ + ∑ μ, ∑ ν, g (X 0 l) μ ν * deriv (X 0) l μ * dv ν)) 0 := by
  intro h
  set G : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] with hG
  set e0 : Pt := ![1, 0, 0, 0] with he0
  set e1 : Pt := ![0, 1, 0, 0] with he1
  have hdX : ∀ ε : ℝ, deriv (fun l : ℝ => l • (e0 + ε • e1)) 0 = e0 + ε • e1 := fun ε => by
    have := (hasDerivAt_id' (0 : ℝ)).smul_const (e0 + ε • e1)
    rw [one_smul] at this
    exact this.deriv
  have h1 : HasDerivAt (fun ε : ℝ => (fun l : ℝ => l • (e0 + ε • e1)) 0) 0 0 := by
    simp only [zero_smul]; exact hasDerivAt_const _ _
  have h2 : HasDerivAt (fun ε : ℝ => deriv (fun l : ℝ => l • (e0 + ε • e1)) 0) e1 0 := by
    simp only [hdX]
    have := ((hasDerivAt_id' (0 : ℝ)).smul_const e1).const_add e0
    rwa [one_smul] at this
  have hw : ∀ ε : ℝ, wsq (fun _ => G) (fun l : ℝ => l • (e0 + ε • e1)) 0 = 1 + ε ^ 2 := fun ε => by
    rw [wsq, hdX]
    simp [quad, Fin.sum_univ_four, hG, he0, he1]
    ring
  have hpos : 0 < wsq (fun _ => G) (fun l : ℝ => l • (e0 + (0 : ℝ) • e1)) 0 := by rw [hw]; norm_num
  have hd := h (fun _ => G) (fun (ε l : ℝ) => l • (e0 + ε • e1)) 0 0 e1 h1 h2
    (fun μ ν => differentiableAt_const _) hpos
  have hfun : (fun ε => dsdl (fun _ => G) (fun l : ℝ => l • (e0 + ε • e1)) 0) = fun ε => Real.sqrt (1 + ε ^ 2) := by
    funext ε; rw [dsdl, hw]
  have hreal : HasDerivAt (fun ε : ℝ => Real.sqrt (1 + ε ^ 2)) 0 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)
    simpa using this
  rw [hfun] at hd
  have hval := hd.unique hreal
  have hw0 : dsdl (fun _ => G) (fun l : ℝ => l • (e0 + (0 : ℝ) • e1)) 0 = 1 := by
    rw [dsdl, hw]; norm_num
  rw [hw0, hdX] at hval
  simp [Fin.sum_univ_four, hG, he0, he1] at hval

/-- `EqChr23` needs the symmetry of g; det g ≠ 0 alone does not give it. For the field G(y) = [[1 + y₂, 1], [0, 1]] ⊕ 1
⊕ 1 (det G = 1 + y₂, so 1 at y = 0), {11, 1} of (23) is 0 at y = 0 and the `Einstein1915.Nov4.chr` of the 4 November
paper is ½. -/
theorem chr23_needs_symm : ∃ g : Pt → Matrix (Fin 4) (Fin 4) ℝ, (g 0).det ≠ 0 ∧
    chr23 g 0 0 0 0 = 0 ∧ chr g 0 0 0 0 = 1 / 2 := by
  set G : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun y => !![1 + y 1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    with hG
  set Gi : Matrix (Fin 4) (Fin 4) ℝ := !![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] with hGi
  have hmul : G 0 * Gi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hG, hGi, Matrix.mul_apply, Fin.sum_univ_four]
  have hinv : (G 0)⁻¹ = Gi := Matrix.inv_eq_right_inv hmul
  have hdet : (G 0).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hmul
    rw [det_mul, h0, zero_mul, det_one] at this
    norm_num at this
  -- the derivatives of the entries at 0: only g₀₀ = 1 + y₁ varies, along e₁ (Lean's index 1)
  have hpd00 : ∀ c, pd (fun y => G y 0 0) c 0 = (Pi.single c (1 : ℝ) : Pt) 1 := by
    intro c
    have hf : HasFDerivAt (fun y : Pt => 1 + y 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)
        (0 : Pt) := (hasFDerivAt_apply 1 (0 : Pt)).const_add 1
    have he : (fun y => G y 0 0) = fun y : Pt => 1 + y 1 := by funext y; simp [hG]
    rw [pd, he, hf.fderiv]; rfl
  have hpdc : ∀ μ ν c, (μ, ν) ≠ (0, 0) → pd (fun y => G y μ ν) c 0 = 0 := by
    intro μ ν c hμν
    have he : (fun y => G y μ ν) = fun _ => G 0 μ ν := by
      funext y
      fin_cases μ <;> fin_cases ν <;> simp_all
    rw [he]; simp [pd]
  have hb0 : br G 0 0 0 0 = 0 := by
    simp only [br, hpd00]; simp
  have hb1 : br G 0 0 1 0 = -1 / 2 := by
    simp only [br]; rw [hpdc 0 1 0 (by decide), hpd00]; simp; norm_num
  have hb2 : br G 0 0 2 0 = 0 := by
    simp only [br]; rw [hpdc 0 2 0 (by decide), hpd00]; simp
  have hb3 : br G 0 0 3 0 = 0 := by
    simp only [br]; rw [hpdc 0 3 0 (by decide), hpd00]; simp
  refine ⟨G, hdet, ?_, ?_⟩
  · simp only [chr23, gup_apply, hinv, Fin.sum_univ_four, hb0, hb1, hb2, hb3]
    simp [hGi]
  · simp only [chr, hinv, Fin.sum_univ_four, hb0, hb1, hb2, hb3]
    simp [hGi]
    norm_num

/-- Reversing the parameter. κ_σ of t ↦ x(−t) at t is κ_σ of x at −t, for every g and x (no regularity: `deriv_comp_neg`
holds for every function). -/
theorem kappa_reverse (x : ℝ → Pt) (σ : Fin 4) (t : ℝ) :
    kappa g (fun s => x (-s)) σ t = kappa g x σ (-t) := by
  have hd : ∀ s, deriv (fun s => x (-s)) s = -deriv x (-s) := fun s => deriv_comp_neg (f := x) (x := s)
  have hw : ∀ s, dsdl g (fun s => x (-s)) s = dsdl g x (-s) := by
    intro s
    simp only [dsdl, wsq, hd, quad, Pi.neg_apply]
    congr 1
    exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by ring
  set Pm : ℝ → ℝ := fun m => (∑ μ, g (x m) μ σ * deriv x m μ) / dsdl g x m with hPm
  have hP : (fun l' => (∑ μ, g (x (-l')) μ σ * deriv (fun s => x (-s)) l' μ) / dsdl g (fun s => x (-s)) l')
      = fun l' => -Pm (-l') := by
    funext l'
    simp only [hd, hw, hPm, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_div]
  have hdP : deriv (fun l' => -Pm (-l')) t = deriv Pm (-t) := by
    rw [show (fun l' => -Pm (-l')) = -(fun l' => Pm (-l')) from rfl, deriv.neg, deriv_comp_neg, neg_neg]
  simp only [kappa]
  rw [hP, hdP, hw t, hd t]
  congr 1
  congr 1
  exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by simp only [Pi.neg_apply]; ring

/-- For a decreasing change of parameter (dφ/dt < 0), κ_σ of x ∘ φ at t is |dφ/dt| times κ_σ of x at φ(t). With
`EqReparam` (dφ/dt > 0): κ_σ scales by |dφ/dt| for every change of parameter with dφ/dt ≠ 0. -/
theorem kappa_comp_neg {x : ℝ → Pt} {U : Set Pt} (φ : ℝ → ℝ) (t : ℝ) (hU : IsOpen U)
    (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hx : ContDiff ℝ 2 x) (hφ : ContDiff ℝ 1 φ)
    (hneg : deriv φ t < 0) (hxU : x (φ t) ∈ U) (hw : 0 < wsq g x (φ t)) (σ : Fin 4) :
    kappa g (x ∘ φ) σ t = |deriv φ t| * kappa g x σ (φ t) := by
  have hdψ : deriv (fun s => -φ s) t = -deriv φ t := deriv.neg
  have hxr : ContDiff ℝ 2 (fun s => x (-s)) := hx.comp contDiff_neg
  have hwr : wsq g (fun s => x (-s)) (-φ t) = wsq g x (φ t) := by
    have hd : deriv (fun s => x (-s)) (-φ t) = -deriv x (φ t) := by
      rw [deriv_comp_neg (f := x) (x := -φ t), neg_neg]
    simp only [wsq, hd, neg_neg, quad, Pi.neg_apply]
    exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by ring
  have hcomp : x ∘ φ = (fun s => x (-s)) ∘ fun s => -φ s := by funext s; simp
  have key := kappa_comp (g := g) (x := fun s => x (-s)) (U := U) (fun s => -φ s) t hU hg hxr hφ.neg
    (by rw [hdψ]; linarith) (by simpa using hxU) (by rw [hwr]; exact hw) σ
  rw [hcomp, key, hdψ, kappa_reverse, neg_neg, abs_of_neg hneg]

/-- In the constant field (4) every C¹ curve c with c(0) = `nullLine 0` and c(1) = `nullLine 1` that is causal and
future-directed on [0, 1] (w² ≥ 0, dx₄/dλ ≥ 0) has ∫ds = 0 from 0 to 1: dx₄/dλ − dx₁/dλ ≥ 0 has integral 0, so it
vanishes, and then w² = −(dx₂/dλ)² − (dx₃/dλ)² ≤ 0. -/
theorem len_causal_null (c : ℝ → Pt) (hc : ContDiff ℝ 1 c) (h0 : c 0 = nullLine 0) (h1 : c 1 = nullLine 1)
    (hcausal : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ wsq flatMetric c l) (hfut : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ deriv c l 3) :
    len flatMetric c 0 1 = 0 := by
  have hw : ∀ l, wsq flatMetric c l
      = -(deriv c l 0) ^ 2 - (deriv c l 1) ^ 2 - (deriv c l 2) ^ 2 + (deriv c l 3) ^ 2 := by
    intro l; simp [wsq, quad, Fin.sum_univ_four, flatMetric, Matrix.diagonal_apply]; ring
  have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hcd : ∀ l, HasDerivAt c (deriv c l) l := fun l => (hc.differentiable (by norm_num) l).hasDerivAt
  set f : ℝ → ℝ := fun l => deriv c l 3 - deriv c l 0 with hf
  have hfc : Continuous f := ((continuous_apply 3).comp hdc).sub ((continuous_apply 0).comp hdc)
  have hfnn : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ f l := by
    intro l hl
    have hq := hcausal l hl
    rw [hw] at hq
    have h3 := hfut l hl
    simp only [hf]
    nlinarith [sq_nonneg (deriv c l 1), sq_nonneg (deriv c l 2), sq_nonneg (deriv c l 3 + deriv c l 0)]
  have hint : ∫ l in (0 : ℝ)..1, f l = 0 := by
    have hderiv : ∀ l ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun l => c l 3 - c l 0) (f l) l := fun l _ =>
      (hasDerivAt_pi.mp (hcd l) 3).sub (hasDerivAt_pi.mp (hcd l) 0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hfc.intervalIntegrable _ _), h0, h1]
    simp [nullLine]
  have hf0 : ∀ l ∈ Icc (0 : ℝ) 1, f l = 0 := by
    intro l hl
    by_contra hne
    have hpos : 0 < f l := lt_of_le_of_ne (hfnn l hl) (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hfc l (f l / 2) (by linarith)
    have hab : max 0 (l - δ) < min 1 (l + δ) := by
      rcases hl with ⟨hl0, hl1⟩
      apply max_lt <;> apply lt_min <;> linarith
    have hpos' : ∀ y ∈ Ioo (max 0 (l - δ)) (min 1 (l + δ)), 0 < f y := by
      intro y hy
      have hy1 : l - δ < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      have hy2 : y < l + δ := lt_of_lt_of_le hy.2 (min_le_right _ _)
      have hd : dist y l < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have := hball y hd
      rw [Real.dist_eq, abs_lt] at this
      linarith
    have hI := intervalIntegral.intervalIntegral_pos_of_pos_on (hfc.intervalIntegrable _ _) hpos' hab
    have hmono : ∫ y in max 0 (l - δ)..min 1 (l + δ), f y ≤ ∫ y in (0 : ℝ)..1, f y := by
      apply intervalIntegral.integral_mono_interval (le_max_left _ _) hab.le (min_le_left _ _)
      · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun y hy => hfnn y ⟨hy.1.le, hy.2⟩
      · exact hfc.intervalIntegrable _ _
    linarith
  have hz : ∀ l ∈ uIcc (0 : ℝ) 1, dsdl flatMetric c l = 0 := by
    intro l hl
    rw [Set.uIcc_of_le zero_le_one] at hl
    have hfl := hf0 l hl
    simp only [hf] at hfl
    have hc3 : deriv c l 3 = deriv c l 0 := by linarith
    rw [dsdl]
    apply Real.sqrt_eq_zero'.mpr
    rw [hw, hc3]
    nlinarith [sq_nonneg (deriv c l 1), sq_nonneg (deriv c l 2)]
  unfold len
  rw [intervalIntegral.integral_congr hz]
  simp

/-- For families: along any family jointly C² with the ends of `nullLine` whose curves are causal and future-directed on
[0, 1], ∫ds is 0 for every ε, so ε ↦ ∫ds has derivative 0 at ε = 0. The non-stationarity of `EqNullNotStationary` comes
from families through spacelike curves, where the real root is 0. -/
theorem nullLine_causal_family (X : ℝ → ℝ → Pt) (hX : ContDiff ℝ 2 (fun p : ℝ × ℝ => X p.1 p.2))
    (e0 : ∀ ε, X ε 0 = nullLine 0) (e1 : ∀ ε, X ε 1 = nullLine 1)
    (hcausal : ∀ ε, ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ wsq flatMetric (X ε) l)
    (hfut : ∀ ε, ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ deriv (X ε) l 3) :
    HasDerivAt (fun ε => len flatMetric (X ε) 0 1) 0 0 := by
  have hC : ∀ ε, ContDiff ℝ 1 (X ε) := fun ε =>
    ((hX.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) : ContDiff ℝ 1 fun l => X ε l)
  have h : (fun ε => len flatMetric (X ε) 0 1) = fun _ => 0 :=
    funext fun ε => len_causal_null (X ε) (hC ε) (e0 ε) (e1 ε) (hcausal ε) (hfut ε)
  rw [h]
  exact hasDerivAt_const _ _

/-! ### A stationary line that is no extremum -/

/-- g = diag(−1, −1, −1, 1 + 20 x₁²) (Lean's index 0 for x₁): the values (4) of p. 778 with g₄₄ raised off the line
x₁ = 0. -/
noncomputable def saddleMetric : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun y => Matrix.diagonal ![-1, -1, -1, 1 + 20 * y 0 ^ 2]

/-- The family ε, λ ↦ λ e₄ + ε h(λ) e₁. -/
def saddleFamily (h : ℝ → ℝ) (ε : ℝ) : ℝ → Pt := fun l => l • ![0, 0, 0, 1] + (ε * h l) • ![1, 0, 0, 0]

theorem sqrt_one_add_le {t : ℝ} (ht : -1 ≤ t) : Real.sqrt (1 + t) ≤ 1 + t / 2 := by
  calc Real.sqrt (1 + t) ≤ Real.sqrt ((1 + t / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    _ = 1 + t / 2 := Real.sqrt_sq (by linarith)

theorem le_sqrt_one_add {t : ℝ} (ht : -1 ≤ t) : 1 + t / 2 - t ^ 2 / 2 ≤ Real.sqrt (1 + t) := by
  have hs := Real.sqrt_nonneg (1 + t)
  have hsq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + t)
  set s := Real.sqrt (1 + t)
  have ht' : t = s ^ 2 - 1 := by linarith
  rw [ht']
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (s - 1)) hs) (by linarith : (0 : ℝ) ≤ s + 2)]

theorem wsq_saddleFamily {h h' : ℝ → ℝ} (hh : ∀ l, HasDerivAt h (h' l) l) (ε l : ℝ) :
    wsq saddleMetric (saddleFamily h ε) l = 1 + ε ^ 2 * (20 * h l ^ 2 - h' l ^ 2) := by
  have hd : HasDerivAt (saddleFamily h ε) (![0, 0, 0, 1] + (ε * h' l) • ![1, 0, 0, 0]) l := by
    have := ((hasDerivAt_id' l).smul_const (![0, 0, 0, 1] : Pt)).add
      (((hh l).const_mul ε).smul_const (![1, 0, 0, 0] : Pt))
    rw [one_smul] at this
    exact this
  rw [wsq, hd.deriv]
  simp [quad, Fin.sum_univ_four, saddleMetric, saddleFamily, Matrix.diagonal_apply]
  ring

theorem saddleMetric_det (y : Pt) : (saddleMetric y).det = -(1 + 20 * y 0 ^ 2) := by
  simp [saddleMetric, Matrix.det_diagonal, Fin.prod_univ_four]

theorem saddleMetric_symm (y : Pt) (μ ν : Fin 4) : saddleMetric y μ ν = saddleMetric y ν μ := by
  rcases eq_or_ne μ ν with rfl | h
  · rfl
  · simp [saddleMetric, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h.symm]

theorem saddleFamily_admissible {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (h0 : h 0 = 0) (h1 : h 1 = 0) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => saddleFamily h p.1 p.2) ∧
      saddleFamily h 0 = (fun l => l • ![0, 0, 0, 1]) ∧
      (∀ ε, saddleFamily h ε 0 = (0 : ℝ) • ![0, 0, 0, 1]) ∧ ∀ ε, saddleFamily h ε 1 = (1 : ℝ) • ![0, 0, 0, 1] := by
  refine ⟨?_, ?_, fun ε => ?_, fun ε => ?_⟩
  · simp only [saddleFamily]
    exact (contDiff_snd.smul contDiff_const).add
      ((contDiff_fst.mul (hh.comp contDiff_snd)).smul contDiff_const)
  · funext l; simp [saddleFamily]
  · simp [saddleFamily, h0]
  · simp [saddleFamily, h1]

/-- The two families of `stationary_not_extremum` are admissible for `Stationary` between 0 and 1. -/
theorem saddle_families_admissible :
    (ContDiff ℝ 2 (fun p : ℝ × ℝ => saddleFamily (fun l => l * (1 - l)) p.1 p.2) ∧
      saddleFamily (fun l => l * (1 - l)) 0 = (fun l => l • ![0, 0, 0, 1]) ∧
      (∀ ε, saddleFamily (fun l => l * (1 - l)) ε 0 = (0 : ℝ) • ![0, 0, 0, 1]) ∧
      ∀ ε, saddleFamily (fun l => l * (1 - l)) ε 1 = (1 : ℝ) • ![0, 0, 0, 1]) ∧
    (ContDiff ℝ 2 (fun p : ℝ × ℝ => saddleFamily (fun l => l * (1 - l) * (1 - 2 * l)) p.1 p.2) ∧
      saddleFamily (fun l => l * (1 - l) * (1 - 2 * l)) 0 = (fun l => l • ![0, 0, 0, 1]) ∧
      (∀ ε, saddleFamily (fun l => l * (1 - l) * (1 - 2 * l)) ε 0 = (0 : ℝ) • ![0, 0, 0, 1]) ∧
      ∀ ε, saddleFamily (fun l => l * (1 - l) * (1 - 2 * l)) ε 1 = (1 : ℝ) • ![0, 0, 0, 1]) :=
  ⟨saddleFamily_admissible (by fun_prop) (by norm_num) (by norm_num),
    saddleFamily_admissible (by fun_prop) (by norm_num) (by norm_num)⟩

/-- a stationary line that gives no extremum, in the signature (4). In `saddleMetric` (symmetric, det g = −(1 + 20 x₁²)
≠ 0, each g_{μν} a polynomial) the line λ ↦ λ e₄ has w = 1, ∫ds = 1 from 0 to 1, and is stationary between 0 and 1;
along the family λ e₄ + ε λ(1 − λ) e₁ ∫ds is longer for 0 < ε² < 1/6, along λ e₄ + ε λ(1 − λ)(1 − 2λ) e₁ shorter for 0 <
ε² ≤ 1 (both families admissible: `saddle_families_admissible`). The second variations ∫(20h² − h′²) dλ are 1/3 and
−11/105 (the Rayleigh quotients ∫h′²/∫h² of the two h are 10 and 42, on either side of 20). -/
theorem stationary_not_extremum :
    Stationary saddleMetric (fun l => l • ![0, 0, 0, 1]) 0 1 ∧
      len saddleMetric (fun l => l • ![0, 0, 0, 1]) 0 1 = 1 ∧
      (∀ ε : ℝ, ε ≠ 0 → ε ^ 2 < 1 / 6 → 1 < len saddleMetric (saddleFamily (fun l => l * (1 - l)) ε) 0 1) ∧
      ∀ ε : ℝ, ε ≠ 0 → ε ^ 2 ≤ 1 →
        len saddleMetric (saddleFamily (fun l => l * (1 - l) * (1 - 2 * l)) ε) 0 1 < 1 := by
  set e4 : Pt := ![0, 0, 0, 1] with he4
  have hdx : ∀ l, HasDerivAt (fun l : ℝ => l • e4) e4 l := fun l => by
    have := (hasDerivAt_id' l).smul_const e4
    rwa [one_smul] at this
  have hdx' : deriv (fun l : ℝ => l • e4) = fun _ => e4 := funext fun l => (hdx l).deriv
  have hw : ∀ l, wsq saddleMetric (fun l : ℝ => l • e4) l = 1 := fun l => by
    unfold wsq
    rw [hdx']
    simp [quad, Fin.sum_univ_four, saddleMetric, he4, Matrix.diagonal_apply]
  have hs1 : ∀ l, dsdl saddleMetric (fun l : ℝ => l • e4) l = 1 := fun l => by
    rw [dsdl, hw, Real.sqrt_one]
  -- the derivative of g₄₄ = 1 + 20 x₁² vanishes on the line x₁ = 0
  have hpd33 : ∀ σ (y : Pt), y 0 = 0 → pd (fun y => saddleMetric y 3 3) σ y = 0 := by
    intro σ y hy
    have he : (fun y => saddleMetric y 3 3) = fun y : Pt => 1 + 20 * (y 0 * y 0) := by
      funext y; simp [saddleMetric]; ring
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) y
    have hf := ((h0.mul h0).const_mul (20 : ℝ)).const_add (1 : ℝ)
    rw [pd, he, HasFDerivAt.fderiv (f := fun y : Pt => 1 + 20 * (y 0 * y 0)) hf]
    simp [hy]
  have hgC : ∀ μ ν, ContDiffOn ℝ 1 (fun y => saddleMetric y μ ν) univ := by
    intro μ ν
    apply ContDiff.contDiffOn
    rcases eq_or_ne μ ν with rfl | h
    · simp only [saddleMetric, Matrix.diagonal_apply_eq]
      fin_cases μ <;> simp <;> fun_prop
    · simp only [saddleMetric, Matrix.diagonal_apply_ne _ h]
      exact contDiff_const
  have hstat : Stationary saddleMetric (fun l => l • e4) 0 1 := by
    refine (stationary_iff_kappa (g := saddleMetric) (x := fun l : ℝ => l • e4) isOpen_univ hgC
      (fun y _ μ ν => saddleMetric_symm y μ ν) (by fun_prop) zero_lt_one (fun _ _ => mem_univ _)
      (fun l _ => by rw [hw]; norm_num)).mpr ?_
    intro σ l _
    have hP : (fun l' => (∑ μ, saddleMetric (l' • e4) μ σ * deriv (fun l : ℝ => l • e4) l' μ)
        / dsdl saddleMetric (fun l : ℝ => l • e4) l') = fun _ => if σ = 3 then 1 else 0 := by
      funext l'
      rw [hs1, hdx']
      fin_cases σ <;> simp [saddleMetric, he4, Matrix.diagonal_apply]
    unfold kappa
    rw [hP, deriv_const, hs1, hdx']
    simp [Fin.sum_univ_four, he4, hpd33 σ ![0, 0, 0, l] (by simp)]
  have hlen1 : len saddleMetric (fun l => l • e4) 0 1 = 1 := by
    unfold len; simp [hs1]
  refine ⟨hstat, hlen1, ?_, ?_⟩
  · -- longer: h = λ(1 − λ), ∫(20h² − h′²) = 1/3
    intro ε hε hε6
    have hh : ∀ l, HasDerivAt (fun l : ℝ => l * (1 - l)) (1 - 2 * l) l := fun l => by
      have := (hasDerivAt_id' l).mul ((hasDerivAt_const l (1 : ℝ)).sub (hasDerivAt_id' l))
      convert this using 1; simp only [Pi.sub_apply]; ring
    have hW := wsq_saddleFamily hh ε
    have hcont : Continuous fun l => dsdl saddleMetric (saddleFamily (fun l => l * (1 - l)) ε) l := by
      have : (fun l => dsdl saddleMetric (saddleFamily (fun l => l * (1 - l)) ε) l)
          = fun l => Real.sqrt (1 + ε ^ 2 * (20 * (l * (1 - l)) ^ 2 - (1 - 2 * l) ^ 2)) := by
        funext l; rw [dsdl, hW]
      rw [this]; fun_prop
    set F : ℝ → ℝ := fun l => l + ε ^ 2 / 2 * (4 * l ^ 5 - 10 * l ^ 4 + 16 / 3 * l ^ 3 + 2 * l ^ 2 - l) - ε ^ 4 * l
      with hF
    set lo : ℝ → ℝ := fun l => 1 + ε ^ 2 / 2 * (20 * (l * (1 - l)) ^ 2 - (1 - 2 * l) ^ 2) - ε ^ 4 with hlo
    have hFd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (lo x) x := by
      intro x _
      have hp := (((((hasDerivAt_pow 5 x).const_mul 4).sub ((hasDerivAt_pow 4 x).const_mul 10)).add
        ((hasDerivAt_pow 3 x).const_mul (16 / 3))).add ((hasDerivAt_pow 2 x).const_mul 2)).sub (hasDerivAt_id' x)
      have := ((hasDerivAt_id' x).add (hp.const_mul (ε ^ 2 / 2))).sub ((hasDerivAt_id' x).const_mul (ε ^ 4))
      exact this.congr_deriv (by simp only [hlo, Nat.reduceSub, Nat.cast_ofNat]; ring)
    have hloI : ∫ l in (0 : ℝ)..1, lo l = 1 + ε ^ 2 / 6 - ε ^ 4 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (Continuous.intervalIntegrable (by rw [hlo]; fun_prop) _ _)]
      simp only [hF]; norm_num; ring
    have hle : ∫ l in (0 : ℝ)..1, lo l
        ≤ len saddleMetric (saddleFamily (fun l => l * (1 - l)) ε) 0 1 := by
      apply intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by rw [hlo]; fun_prop) _ _)
        (hcont.intervalIntegrable _ _)
      intro l hl
      rw [dsdl, hW]
      have hu0 : -1 ≤ 20 * (l * (1 - l)) ^ 2 - (1 - 2 * l) ^ 2 := by
        nlinarith [hl.1, hl.2, sq_nonneg (l * (1 - l))]
      have hu1 : 20 * (l * (1 - l)) ^ 2 - (1 - 2 * l) ^ 2 ≤ 5 / 4 := by
        have h4 : 0 ≤ l * (1 - l) := mul_nonneg hl.1 (by linarith [hl.2])
        have h5 : l * (1 - l) ≤ 1 / 4 := by nlinarith [sq_nonneg (l - 1 / 2)]
        nlinarith [sq_nonneg (1 - 2 * l)]
      have hε1 : ε ^ 2 ≤ 1 := by linarith
      have ht : -1 ≤ ε ^ 2 * (20 * (l * (1 - l)) ^ 2 - (1 - 2 * l) ^ 2) := by
        nlinarith [sq_nonneg ε]
      have hb := le_sqrt_one_add ht
      have hsq : (ε ^ 2 * (20 * (l * (1 - l)) ^ 2 - (1 - 2 * l) ^ 2)) ^ 2 ≤ 2 * ε ^ 4 := by
        have hu2 : (20 * (l * (1 - l)) ^ 2 - (1 - 2 * l) ^ 2) ^ 2 ≤ 2 := by nlinarith
        have : (ε ^ 2 * (20 * (l * (1 - l)) ^ 2 - (1 - 2 * l) ^ 2)) ^ 2
            = ε ^ 4 * (20 * (l * (1 - l)) ^ 2 - (1 - 2 * l) ^ 2) ^ 2 := by ring
        rw [this]
        nlinarith [pow_nonneg (sq_nonneg ε) 2]
      simp only [hlo]
      nlinarith
    have hpos : 0 < ε ^ 2 := by positivity
    nlinarith
  · -- shorter: h = λ(1 − λ)(1 − 2λ), ∫(20h² − h′²) = −11/105
    intro ε hε hε1
    have hh : ∀ l, HasDerivAt (fun l : ℝ => l * (1 - l) * (1 - 2 * l)) (1 - 6 * l + 6 * l ^ 2) l := fun l => by
      have := ((hasDerivAt_id' l).mul ((hasDerivAt_const l (1 : ℝ)).sub (hasDerivAt_id' l))).mul
        ((hasDerivAt_const l (1 : ℝ)).sub ((hasDerivAt_id' l).const_mul 2))
      convert this using 1; simp only [Pi.sub_apply, Pi.mul_apply]; ring
    have hW := wsq_saddleFamily hh ε
    have hcont : Continuous fun l => dsdl saddleMetric (saddleFamily (fun l => l * (1 - l) * (1 - 2 * l)) ε) l := by
      have : (fun l => dsdl saddleMetric (saddleFamily (fun l => l * (1 - l) * (1 - 2 * l)) ε) l)
          = fun l => Real.sqrt (1 + ε ^ 2 * (20 * (l * (1 - l) * (1 - 2 * l)) ^ 2 - (1 - 6 * l + 6 * l ^ 2) ^ 2)) := by
        funext l; rw [dsdl, hW]
      rw [this]; fun_prop
    set F : ℝ → ℝ := fun l => l + ε ^ 2 / 2 * (-l + 6 * l ^ 2 - 28 / 3 * l ^ 3 - 12 * l ^ 4 + 224 / 5 * l ^ 5
      - 40 * l ^ 6 + 80 / 7 * l ^ 7) with hF
    set hi : ℝ → ℝ := fun l => 1 + ε ^ 2 / 2 * (20 * (l * (1 - l) * (1 - 2 * l)) ^ 2 - (1 - 6 * l + 6 * l ^ 2) ^ 2)
      with hhi
    have hFd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (hi x) x := by
      intro x _
      have hp := ((((((hasDerivAt_id' x).neg.add ((hasDerivAt_pow 2 x).const_mul 6)).sub
        ((hasDerivAt_pow 3 x).const_mul (28 / 3))).sub ((hasDerivAt_pow 4 x).const_mul 12)).add
        ((hasDerivAt_pow 5 x).const_mul (224 / 5))).sub ((hasDerivAt_pow 6 x).const_mul 40)).add
        ((hasDerivAt_pow 7 x).const_mul (80 / 7))
      have := (hasDerivAt_id' x).add (hp.const_mul (ε ^ 2 / 2))
      exact this.congr_deriv (by simp only [hhi, Nat.reduceSub, Nat.cast_ofNat]; ring)
    have hhiI : ∫ l in (0 : ℝ)..1, hi l = 1 - 11 * ε ^ 2 / 210 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (Continuous.intervalIntegrable (by rw [hhi]; fun_prop) _ _)]
      simp only [hF]; norm_num; ring
    have hle : len saddleMetric (saddleFamily (fun l => l * (1 - l) * (1 - 2 * l)) ε) 0 1
        ≤ ∫ l in (0 : ℝ)..1, hi l := by
      apply intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by rw [hhi]; fun_prop) _ _)
      intro l hl
      rw [dsdl, hW]
      have hd1 : (1 - 6 * l + 6 * l ^ 2) ^ 2 ≤ 1 := by
        have ha : 1 - 6 * l + 6 * l ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
        have hb : -1 ≤ 1 - 6 * l + 6 * l ^ 2 := by nlinarith [sq_nonneg (l - 1 / 2)]
        nlinarith
      have ht : -1 ≤ ε ^ 2 * (20 * (l * (1 - l) * (1 - 2 * l)) ^ 2 - (1 - 6 * l + 6 * l ^ 2) ^ 2) := by
        nlinarith [sq_nonneg ε, sq_nonneg (l * (1 - l) * (1 - 2 * l))]
      have := sqrt_one_add_le ht
      simp only [hhi]
      linarith
    have hpos : 0 < ε ^ 2 := by positivity
    linarith

end Einstein1916.Grundlage
