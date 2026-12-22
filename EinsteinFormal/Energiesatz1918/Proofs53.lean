import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Energiesatz1918.Statements53
import EinsteinFormal.Energiesatz1918.Statements53b
import EinsteinFormal.Nov1915.Proofs
import EinsteinFormal.Energiesatz1918.Proofs52

/-!
# Proofs for *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), §§ 2–3 and § 5's (23), leg 53

The thirteen Props of `Statements53.lean` and `Statements53b.lean`. Each part keeps its own opens: leg 1's
`pd_eq_of_eventuallyEq`, `pd_const`, `pd_add`, `pd_sub`, `pd_mul`, `pd_neg`, `pd_const_mul`, `pd_sum`; leg 3's `ΓJ`,
`brJ`, `dlow`, `gd`, `ΓJ_symm`, `compatJ`, `ΓJ_jet`, `gd_symm'`; leg 8's `xs`, `ee`, `pd_xs`, `differentiableAt_xs`,
`pd_div_fun`, `pd_pow_fun`, `differentiableAt_div_fun`; leg 24's `gup_apply`, `inv_symm`; leg 27's `gup_symm`; leg 28's
`chr23_eq_chr`; and leg 52's lemmas of `Proofs52.lean` by their own names.

* The integral law (Part A): the slice point (ξ, t) and its derivatives (`hasDerivAt_pt3_time`, `hasDerivAt_pt3_space`,
  `hasLineDerivAt_comp_pt3`); (3) by differentiation under the integral with the dominator of `RegJ`, and § 2's route to
  the »Randbedingung«, ∫ ∂_i f = 0 over ℝ³ for f, ∂_i f integrable (`eq3_i`, `integral_pd_slice_eq_zero`, `eq3_ii`,
  `eq3`); (4) from the derivative 0 on an open preconnected interval (`eq4`); the transition K″ and (5) (`jsig_congr`,
  `eq5_i`, `eq5`); 𝔱₁, 𝔱₂ depend on the field near the point and 𝔗 on its value there (`pd_entry_congr`, `br_congr`,
  `chr23_congr`, `gfd_congr`, `eqLocal`); footnote 2 of p. 453 on the level of the fields (`ucx_slice_congr`,
  `eqFn453`).
* The momentum (Part B): the substitutions x′_μ = ε_μ x_μ + b_μ, ε_μ = ±1, as linear maps (`Leps`, `affI_eq_Leps`,
  `pd_comp_affI`), the field, its inverse, √−g, the symbols, the bracket, 𝔊*, 𝔱₁, 𝔱₂, 𝔗 and 𝔘 carried over
  (`gTr_eq_mul`, `det_gTr`, `sqrtg_gTr`, `gup_gTr`, `chr23_gTr`, `Pbr_gTr`, `t1_gTr`, `t2_gTr`, `Tfr_gTr`, `Ucx_gTr`,
  `U16_gTr`, `eqDiag`); (10), (10a) as bijections of the region (8) and the change of variables (`bij10`, `bij10a`,
  `jsig_aff`, `jsig10`, `jsig10a`, `eq11`); the sphere, (13)–(15) and the rotation paths (`sq4_polMap`, `fderiv_polMap`,
  `sq4_dPol`, `rot12_cont`, `rot14_cont`, `rot12_orth`, `rot14_orth`, `eqSph454`); J₁ = J₂ = J₃ = 0, conditional on a
  transition chart, and for the exact sphere (`eqMom455_of`, `eqMom455`).
* The two charts (Part C): the chart (7) on the region (8) meets `IntLaw` for every σ, through continuity on the compact
  closure in ϑ₁, ϑ₂ and the product integral (`pt3_boxP`, `integrableOn_boxPol_of_cont`, `spdiv_eq`, `intLaw_pol`,
  `jsig_pol`); the chart of the Nachtrag on ℝ³ meets it too, through leg 52's radial integrals (`intLaw_nach`); J₄ = ρ₀V
  against J₄ = 0 (`eq453main`).
* (23) (Part D): at a jet the variation of 𝔊* is Σ ∂𝔊*/∂g^{μν}_α · E over ordered pairs, through leg 52's `alg19a`, the
  compatibility relation and the trace Σ_μν g^{μν} X^α_μν = Y^α (`dGg_eq`, `trace_X`, `eqJet23_jet`, `dGg_symm`), and
  along a C¹ field the jet's symbols are the field's (`eqJet23_field`, `eqJet23`); in the chart (7) the bracket of (23)
  for all (ν, σ) in closed form, each entry (c + p sin² ϑ₁ + k sin ϑ₁ cos ϑ₁) (u cos ϑ₂ + v sin ϑ₂ + w cos ϑ₂/sin² ϑ₂)
  with the tables `cP`, `pP`, `kP`, `uB`, `vB`, `wB` (`triF`, `biF`, `Spol`, `S23_pol`), its divergence −𝔘^ν_σ on the
  open box for λR² = 1, ρ₀ = 2/(R²ϰ) (`pd_Spol`, `rel_lam`, `divS_pol`); in the chart of the Nachtrag in closed form
  (`Snach`, `S23_nach`) and its divergence −𝔘^ν_σ at every point (`pd_xw`, `pd_comb`, `divS_nach`, `eq23`); where J₄
  sits, S^{α4}_4 = (F₁, F₂, 0, 0), 𝔘⁴₄ = −(∂F₁/∂ϑ₁ + ∂F₂/∂ϑ₂), F₁ = 0 on ϑ₁ = 0, π, and J₄ = −∫∫[F₂]_{ϑ₂=0}^{ϑ₂=π} = ρ₀V
  (`F1pol_eq`, `F2pol_eq`, `eqFlux23`).

`#print axioms` of each of the thirteen: `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option autoImplicit false

namespace Einstein1918.Energiesatz

/-! ## Part A: the integral law -/

section PartA

open Matrix Finset MeasureTheory Filter Topology Set
open Einstein1915.Nov4 (Pt pd br pd_eq_of_eventuallyEq)
open Einstein1916.Grundlage (sqrtg gup chr23)

/-! ## The slice point (ξ, t): its derivatives in t and along the spatial axes -/

theorem hasDerivAt_pt3_time (ξ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => pt3 ξ s) (Pi.single 3 1) t := by
  refine hasDerivAt_pi.2 fun j => ?_
  fin_cases j <;> simp [pt3, hasDerivAt_const, hasDerivAt_id']

theorem hasDerivAt_pt3_space (ξ : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => pt3 (ξ + s • Pi.single i 1) t) (Pi.single (Fin.castSucc i) 1) 0 := by
  refine hasDerivAt_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [pt3, hasDerivAt_const] <;>
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add _)

/-- Along the time axis of the slice the derivative of f ∘ pt3 is ∂f/∂x₄. -/
theorem hasDerivAt_comp_pt3_time {f : Pt → ℝ} {ξ : Fin 3 → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (pt3 ξ t)) :
    HasDerivAt (fun s => f (pt3 ξ s)) (pd f 3 (pt3 ξ t)) t := by
  exact hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pt3_time ξ t)

/-- Along the spatial axis i the line derivative of ξ ↦ f(pt3 ξ t) is ∂f/∂xᵢ. -/
theorem hasLineDerivAt_comp_pt3 {f : Pt → ℝ} {ξ : Fin 3 → ℝ} {t : ℝ} (i : Fin 3)
    (hf : DifferentiableAt ℝ f (pt3 ξ t)) :
    HasLineDerivAt ℝ (fun η => f (pt3 η t)) (pd f (Fin.castSucc i) (pt3 ξ t)) ξ (Pi.single i 1) := by
  have h0 : pt3 (ξ + (0 : ℝ) • Pi.single i 1) t = pt3 ξ t := by simp
  have hf' : DifferentiableAt ℝ f (pt3 (ξ + (0 : ℝ) • Pi.single i 1) t) := by rwa [h0]
  have := hf'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pt3_space ξ t i)
  rw [HasLineDerivAt]
  simpa [pd, h0, Function.comp_def] using this

/-! ## (3), (4), (5): the integral law on a fixed spatial domain -/

theorem sum_four_split (F : Fin 4 → ℝ) : ∑ ν, F ν = (∑ i : Fin 3, F (Fin.castSucc i)) + F 3 := by
  rw [Fin.sum_univ_castSucc]; rfl

theorem eq3_i : ∀ (U : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (I : Set ℝ) (σ : Fin 4),
    MeasurableSet Ω → IsOpen I → IntLaw U Ω I σ → ∀ t ∈ I, HasDerivAt (Jsig U Ω σ) 0 t := by
  intro U Ω I σ hΩ hI hL t ht
  obtain ⟨hlaw, hrand, hint, hmeas, F, hFint, hFb⟩ := hL
  have hnhds : I ∈ 𝓝 t := hI.mem_nhds ht
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun s ξ => U 3 σ (pt3 ξ s)) (F' := fun s ξ => pd (U 3 σ) 3 (pt3 ξ s)) (bound := F) hnhds
    (Filter.eventually_of_mem hnhds fun s hs => (hint s hs).aestronglyMeasurable) (hint t ht)
    (hmeas t ht)
    ((ae_restrict_iff' hΩ).2 (Eventually.of_forall fun ξ hξ s hs => by
      simpa [Real.norm_eq_abs] using hFb ξ hξ s hs))
    hFint
    ((ae_restrict_iff' hΩ).2 (Eventually.of_forall fun ξ hξ s hs =>
      hasDerivAt_comp_pt3_time ((hlaw ξ hξ s hs).1 3)))
  have hzero : ∫ ξ in Ω, pd (U 3 σ) 3 (pt3 ξ t) = 0 := by
    have hEq : EqOn (fun ξ => pd (U 3 σ) 3 (pt3 ξ t)) (fun ξ => -SpDiv U σ (pt3 ξ t)) Ω := by
      intro ξ hξ
      have h1 := (hlaw ξ hξ t ht).2
      rw [sum_four_split] at h1
      simp only [SpDiv]
      linarith
    rw [setIntegral_congr_fun hΩ hEq, integral_neg, (hrand t ht).2, neg_zero]
  have h2 := key.2
  rw [hzero] at h2
  exact h2

theorem integral_pd_slice_eq_zero (f : Pt → ℝ) (i : Fin 3) (t : ℝ)
    (hd : ∀ ξ : Fin 3 → ℝ, DifferentiableAt ℝ f (pt3 ξ t))
    (hf : Integrable fun ξ => f (pt3 ξ t))
    (hdf : Integrable fun ξ => pd f (Fin.castSucc i) (pt3 ξ t)) :
    ∫ ξ, pd f (Fin.castSucc i) (pt3 ξ t) = 0 := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : Fin 3 → ℝ => (1 : ℝ)) (f' := fun _ => (0 : ℝ))
    (g := fun ξ => f (pt3 ξ t)) (g' := fun ξ => pd f (Fin.castSucc i) (pt3 ξ t))
    (v := Pi.single i 1) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simp) (by simpa using hdf) (by simpa using hf)
    (fun x _ => by rw [HasLineDerivAt]; exact hasDerivAt_const _ _)
    (fun x _ => hasLineDerivAt_comp_pt3 i (hd x))
  simpa using this

theorem eq3_ii : ∀ (U : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4) (t : ℝ),
    (∀ (i : Fin 3) (ξ : Fin 3 → ℝ), DifferentiableAt ℝ (U (Fin.castSucc i) σ) (pt3 ξ t)) →
    (∀ i : Fin 3, Integrable (fun ξ => U (Fin.castSucc i) σ (pt3 ξ t))) →
    (∀ i : Fin 3, Integrable (fun ξ => pd (U (Fin.castSucc i) σ) (Fin.castSucc i) (pt3 ξ t))) →
    Rand U Set.univ σ t := by
  intro U σ t hd hf hdf
  have hsum : Integrable fun ξ => SpDiv U σ (pt3 ξ t) := by
    simp only [SpDiv]
    exact integrable_finsetSum _ fun i _ => hdf i
  refine ⟨by simpa [IntegrableOn] using hsum, ?_⟩
  rw [Measure.restrict_univ]
  simp only [SpDiv]
  rw [integral_finsetSum _ fun i _ => hdf i]
  exact Finset.sum_eq_zero fun i _ => integral_pd_slice_eq_zero _ i t (hd i) (hf i) (hdf i)

theorem eq3 : Eq3 := ⟨eq3_i, eq3_ii⟩

theorem eq4 : Eq4 := by
  intro U Ω I σ hΩ hI hIc hL t₁ ht₁ t₂ ht₂
  have hd : ∀ t ∈ I, HasDerivAt (Jsig U Ω σ) 0 t := eq3_i U Ω I σ hΩ hI hL
  exact hI.is_const_of_deriv_eq_zero hIc (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ht₁ ht₂

theorem jsig_congr {U V : Fin 4 → Fin 4 → Pt → ℝ} {Ω : Set (Fin 3 → ℝ)} {σ : Fin 4} {t : ℝ}
    (hΩ : MeasurableSet Ω) (h : ∀ ξ ∈ Ω, U 3 σ (pt3 ξ t) = V 3 σ (pt3 ξ t)) :
    Jsig U Ω σ t = Jsig V Ω σ t := by
  simp only [Jsig, JN]
  exact setIntegral_congr_fun hΩ fun ξ hξ => h ξ hξ

theorem eq5_i : ∀ (U U' U'' : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (I'' : Set ℝ) (σ : Fin 4) (t₁ t₂' : ℝ),
    MeasurableSet Ω → IsOpen I'' → IsPreconnected I'' → t₁ ∈ I'' → t₂' ∈ I'' → IntLaw U'' Ω I'' σ →
    (∀ ξ ∈ Ω, U'' 3 σ (pt3 ξ t₁) = U 3 σ (pt3 ξ t₁)) → (∀ ξ ∈ Ω, U'' 3 σ (pt3 ξ t₂') = U' 3 σ (pt3 ξ t₂')) →
    Jsig U Ω σ t₁ = Jsig U' Ω σ t₂' := by
  intro U U' U'' Ω I'' σ t₁ t₂' hΩ hI hIc h1 h2 hL e1 e2
  rw [← jsig_congr hΩ e1, eq4 U'' Ω I'' σ hΩ hI hIc hL t₁ h1 t₂' h2, jsig_congr hΩ e2]

theorem eq5 : Eq5 := by
  refine ⟨eq5_i, ?_⟩
  intro U U' U'' Ω I I' I'' σ t₁ t₂' hΩ hI hIc hI' hIc' hI'' hIc'' h1 h2 h1'' h2'' hL hL' hL'' e1 e2 t ht t' ht'
  rw [eq4 U Ω I σ hΩ hI hIc hL t ht t₁ h1, eq5_i U U' U'' Ω I'' σ t₁ t₂' hΩ hI'' hIc'' h1'' h2'' hL'' e1 e2,
    eq4 U' Ω I' σ hΩ hI' hIc' hL' t₂' h2 t' ht']

/-! ## What "ohne Verletzung der Stetigkeit … zusammenfällt" gives, and footnote 2 of p. 453 -/

section Local

variable {g g'' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}

theorem pd_entry_congr (h : g'' =ᶠ[𝓝 y] g) (a b c : Fin 4) :
    pd (fun z => g'' z a b) c y = pd (fun z => g z a b) c y :=
  pd_eq_of_eventuallyEq (h.mono fun z hz => by simp only [hz]) c

theorem br_congr (h : g'' =ᶠ[𝓝 y] g) (μ ν α : Fin 4) : br g'' μ ν α y = br g μ ν α y := by
  simp only [br, pd_entry_congr h]

theorem chr23_congr (h : g'' =ᶠ[𝓝 y] g) (μ ν τ : Fin 4) : chr23 g'' μ ν τ y = chr23 g μ ν τ y := by
  simp only [chr23, br_congr h, h.eq_of_nhds]

theorem gfd_congr (h : g'' =ᶠ[𝓝 y] g) (σ μ ν : Fin 4) : gfd g'' σ y μ ν = gfd g σ y μ ν :=
  pd_eq_of_eventuallyEq (h.mono fun z hz => by simp only [gf, sqrtg, hz]) σ

end Local

theorem eqLocal : EqLocal := by
  intro κ lam g g'' y h ν σ
  have hy : g'' y = g y := h.eq_of_nhds
  refine ⟨by simp only [t1, GstarL, sqrtg, hy], ?_, fun u ρ₀ => by simp only [Tfr, sqrtg, hy]⟩
  simp only [t2, GstarP, Pbr, dG19a, sqrtg, hy, chr23_congr h, gfd_congr h]

theorem ucx_slice_congr {κ lam : ℝ} {g g'' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {T T'' : Fin 4 → Fin 4 → Pt → ℝ}
    {σ : Fin 4} {y : Pt} (h : g'' =ᶠ[𝓝 y] g) (hT : T'' 3 σ y = T 3 σ y) :
    Ucx κ lam g'' T'' 3 σ y = Ucx κ lam g T 3 σ y := by
  obtain ⟨h1, h2, -⟩ := eqLocal κ lam g g'' y h 3 σ
  simp only [Ucx, h1, h2, hT]

theorem eqFn453 : EqFn453 := by
  intro κ lam g g' g'' T T' T'' Ω I'' σ t₁ t₂' hΩ hI hIc h1 h2 e1 e2 hL
  exact eq5_i _ _ _ Ω I'' σ t₁ t₂' hΩ hI hIc h1 h2 hL
    (fun ξ hξ => ucx_slice_congr (e1 ξ hξ).1 (e1 ξ hξ).2)
    (fun ξ hξ => ucx_slice_congr (e2 ξ hξ).1 (e2 ξ hξ).2)

end PartA

/-! ## Part B: the momentum -/

section PartB

open Matrix Finset MeasureTheory Filter Topology Set
open Einstein1915.Nov4 (Pt pd br pd_const_mul)
open Einstein1916.Grundlage (sqrtg gup chr23 gup_apply)

/-! ## Signs and the substitution x′ = εx + b -/

theorem sv_sq {ε : Fin 4 → ℝ} (hε : SignVec ε) (μ : Fin 4) : ε μ * ε μ = 1 := by
  rcases hε μ with h | h <;> rw [h] <;> norm_num

theorem affI_affE {ε : Fin 4 → ℝ} (hε : SignVec ε) (b : Fin 4 → ℝ) (x : Pt) : affI ε b (affE ε b x) = x := by
  funext μ
  simp only [affI, affE]
  rw [add_sub_cancel_right, ← mul_assoc, sv_sq hε, one_mul]

/-- x ↦ (ε_μ x_μ) as a continuous linear map of ℝ⁴. -/
noncomputable def Leps (ε : Fin 4 → ℝ) : Pt →L[ℝ] Pt :=
  ContinuousLinearMap.pi fun μ => ε μ • ContinuousLinearMap.proj μ

theorem Leps_apply (ε : Fin 4 → ℝ) (z : Pt) (μ : Fin 4) : Leps ε z μ = ε μ * z μ := by
  simp [Leps]

theorem Leps_invol {ε : Fin 4 → ℝ} (hε : SignVec ε) : Function.LeftInverse (Leps ε) (Leps ε) := by
  intro z; funext μ
  rw [Leps_apply, Leps_apply, ← mul_assoc, sv_sq hε, one_mul]

noncomputable def LepsE {ε : Fin 4 → ℝ} (hε : SignVec ε) : Pt ≃L[ℝ] Pt :=
  ContinuousLinearEquiv.equivOfInverse (Leps ε) (Leps ε) (Leps_invol hε) (Leps_invol hε)

theorem LepsE_apply {ε : Fin 4 → ℝ} (hε : SignVec ε) (z : Pt) : LepsE hε z = Leps ε z := rfl

theorem affI_eq_Leps (ε b : Fin 4 → ℝ) (z : Pt) : affI ε b z = Leps ε (z + -b) := by
  funext μ; rw [Leps_apply]; simp [affI, sub_eq_add_neg]

theorem Leps_single (ε : Fin 4 → ℝ) (c : Fin 4) : Leps ε (Pi.single c 1) = ε c • Pi.single c 1 := by
  funext μ; rw [Leps_apply]
  by_cases h : μ = c
  · subst h; simp
  · simp [h]

/-- ∂(f ∘ affI)/∂x′_c = ε_c (∂f/∂x_c) ∘ affI, for every f (differentiable or not). -/
theorem pd_comp_affI {ε : Fin 4 → ℝ} (hε : SignVec ε) (b : Fin 4 → ℝ) (f : Pt → ℝ) (c : Fin 4) (y : Pt) :
    pd (fun z => f (affI ε b z)) c y = ε c * pd f c (affI ε b y) := by
  have e : (fun z => f (affI ε b z)) = fun z => (f ∘ (LepsE hε)) (z + -b) := by
    funext z; simp [affI_eq_Leps, LepsE_apply]
  rw [pd, e, fderiv_comp_add_right, ContinuousLinearEquiv.comp_right_fderiv]
  have h1 : ((LepsE hε : Pt ≃L[ℝ] Pt) : Pt →L[ℝ] Pt) (Pi.single c 1) = ε c • Pi.single c 1 :=
    Leps_single ε c
  rw [ContinuousLinearMap.comp_apply, h1, map_smul, smul_eq_mul, pd, affI_eq_Leps, LepsE_apply]

/-- r · f differentiated, for every r and f. -/
theorem pd_cmul (r : ℝ) (f : Pt → ℝ) (c : Fin 4) (x : Pt) : pd (fun z => r * f z) c x = r * pd f c x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact pd_const_mul hf r c
  · by_cases hr : r = 0
    · subst hr; simp [pd]
    · have hn : ¬ DifferentiableAt ℝ (fun z => r * f z) x := fun h => hf (by
        have := h.const_mul r⁻¹
        simpa [← mul_assoc, inv_mul_cancel₀ hr] using this)
      simp [pd, fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hn]

/-! ## The field, its inverse, its derivatives and the 𝔱 in the new chart -/

section Tr

variable {ε : Fin 4 → ℝ} (hε : SignVec ε) (b : Fin 4 → ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)
include hε

omit hε in
theorem gTr_apply (y : Pt) (μ ν : Fin 4) : gTr ε b g y μ ν = ε μ * ε ν * g (affI ε b y) μ ν := rfl

omit hε in
theorem gTr_eq_mul (y : Pt) : gTr ε b g y = diagonal ε * g (affI ε b y) * diagonal ε := by
  ext μ ν; simp [gTr, diagonal_mul, mul_diagonal]; ring

theorem diag_sq : diagonal ε * diagonal ε = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; arith_congr; funext μ; exact sv_sq hε μ

theorem det_gTr (y : Pt) : (gTr ε b g y).det = (g (affI ε b y)).det := by
  rw [gTr_eq_mul, det_mul, det_mul]
  have h : (diagonal ε).det * (diagonal ε).det = 1 := by rw [← det_mul, diag_sq hε, det_one]
  linear_combination (g (affI ε b y)).det * h

theorem sqrtg_gTr (y : Pt) : sqrtg (gTr ε b g) y = sqrtg g (affI ε b y) := by
  simp only [sqrtg, det_gTr hε]

theorem gup_gTr (y : Pt) (μ ν : Fin 4) : gup (gTr ε b g y) μ ν = ε μ * ε ν * gup (g (affI ε b y)) μ ν := by
  have hD : (diagonal ε)⁻¹ = diagonal ε := inv_eq_right_inv (diag_sq hε)
  rw [gup_apply, gup_apply, gTr_eq_mul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hD]
  simp [diagonal_mul, mul_diagonal]; ring

theorem pd_gTr (μ ν c : Fin 4) (y : Pt) :
    pd (fun z => gTr ε b g z μ ν) c y = ε μ * ε ν * (ε c * pd (fun z => g z μ ν) c (affI ε b y)) := by
  simp only [gTr_apply]
  rw [pd_cmul, pd_comp_affI hε b (fun z => g z μ ν)]

theorem br_gTr (μ ν α : Fin 4) (y : Pt) :
    br (gTr ε b g) μ ν α y = ε μ * ε ν * ε α * br g μ ν α (affI ε b y) := by
  simp only [br, pd_gTr hε]; ring

theorem chr23_gTr (μ ν τ : Fin 4) (y : Pt) :
    chr23 (gTr ε b g) μ ν τ y = ε μ * ε ν * ε τ * chr23 g μ ν τ (affI ε b y) := by
  simp only [chr23, gup_gTr hε, br_gTr hε, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  linear_combination (ε τ * ε μ * ε ν * gup (g (affI ε b y)) τ α * br g μ ν α (affI ε b y)) * sv_sq hε α

theorem sq4e (μ ν α β : Fin 4) : ε μ * ε μ * (ε ν * ε ν) * (ε α * ε α) * (ε β * ε β) = 1 := by
  rw [sv_sq hε, sv_sq hε, sv_sq hε, sv_sq hε]; norm_num

theorem Pbr_gTr (y : Pt) : Pbr (gTr ε b g) y = Pbr g (affI ε b y) := by
  simp only [Pbr, gup_gTr hε, chr23_gTr hε]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  linear_combination (gup (g (affI ε b y)) μ ν *
    (chr23 g μ α β (affI ε b y) * chr23 g ν β α (affI ε b y) -
      chr23 g μ ν α (affI ε b y) * chr23 g α β β (affI ε b y))) * sq4e hε μ ν α β

theorem GstarP_gTr (κ : ℝ) (y : Pt) : GstarP κ (gTr ε b g) y = GstarP κ g (affI ε b y) := by
  simp only [GstarP, sqrtg_gTr hε, Pbr_gTr hε]

theorem GstarL_gTr (κ lam : ℝ) (y : Pt) : GstarL κ lam (gTr ε b g) y = GstarL κ lam g (affI ε b y) := by
  simp only [GstarL, sqrtg_gTr hε]

theorem gf_gTr (y : Pt) (μ ν : Fin 4) : gf (gTr ε b g) y μ ν = ε μ * ε ν * gf g (affI ε b y) μ ν := by
  simp only [gf, sqrtg_gTr hε, gup_gTr hε]; ring

theorem gfd_gTr (σ : Fin 4) (y : Pt) (μ ν : Fin 4) :
    gfd (gTr ε b g) σ y μ ν = ε μ * ε ν * (ε σ * gfd g σ (affI ε b y) μ ν) := by
  simp only [gfd, gf_gTr hε]
  rw [pd_cmul, pd_comp_affI hε b (fun z => gf g z μ ν)]

theorem dl_eps (a c : Fin 4) : dl a c = ε c * ε a * dl a c := by
  unfold dl; split_ifs with h
  · subst h; rw [mul_one, sv_sq hε]
  · simp

theorem trchr_gTr (μ : Fin 4) (y : Pt) :
    ∑ β, chr23 (gTr ε b g) μ β β y = ε μ * ∑ β, chr23 g μ β β (affI ε b y) := by
  simp only [chr23_gTr hε, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  linear_combination (ε μ * chr23 g μ β β (affI ε b y)) * sv_sq hε β

theorem dG19a_gTr (κ : ℝ) (y : Pt) (μ ν α : Fin 4) :
    dG19a κ (gTr ε b g) y μ ν α = ε μ * ε ν * ε α * dG19a κ g (affI ε b y) μ ν α := by
  unfold dG19a
  rw [trchr_gTr hε, trchr_gTr hε, chr23_gTr hε]
  linear_combination (ε μ * (∑ β, chr23 g μ β β (affI ε b y)) / (2 * κ)) * dl_eps hε α ν +
    (ε ν * (∑ β, chr23 g ν β β (affI ε b y)) / (2 * κ)) * dl_eps hε α μ

theorem t1_gTr (κ lam : ℝ) (ν σ : Fin 4) (y : Pt) :
    t1 κ lam (gTr ε b g) ν σ y = ε ν * ε σ * t1 κ lam g ν σ (affI ε b y) := by
  simp only [t1, GstarL_gTr hε]
  linear_combination (1 / 2 * GstarL κ lam g (affI ε b y)) * dl_eps hε ν σ

theorem t2_gTr (κ : ℝ) (ν σ : Fin 4) (y : Pt) :
    t2 κ (gTr ε b g) ν σ y = ε ν * ε σ * t2 κ g ν σ (affI ε b y) := by
  have hs : ∑ μ, ∑ ρ, dG19a κ (gTr ε b g) y μ ρ ν * gfd (gTr ε b g) σ y μ ρ =
      ε ν * ε σ * ∑ μ, ∑ ρ, dG19a κ g (affI ε b y) μ ρ ν * gfd g σ (affI ε b y) μ ρ := by
    simp only [dG19a_gTr hε, gfd_gTr hε, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => ?_
    linear_combination (ε ν * ε σ * dG19a κ g (affI ε b y) μ ρ ν * gfd g σ (affI ε b y) μ ρ * (ε ρ * ε ρ)) *
      sv_sq hε μ + (ε ν * ε σ * dG19a κ g (affI ε b y) μ ρ ν * gfd g σ (affI ε b y) μ ρ) * sv_sq hε ρ
  unfold t2
  rw [GstarP_gTr hε, hs]
  linear_combination (1 / 2 * GstarP κ g (affI ε b y)) * dl_eps hε ν σ

theorem Tfr_gTr (u : Fin 4 → ℝ) (ρ₀ : ℝ) (ν σ : Fin 4) (y : Pt) :
    Tfr (gTr ε b g) (uTr ε u) ρ₀ ν σ y = ε ν * ε σ * Tfr g u ρ₀ ν σ (affI ε b y) := by
  have hs : ∑ α, gTr ε b g y σ α * uTr ε u α = ε σ * ∑ α, g (affI ε b y) σ α * u α := by
    simp only [gTr_apply, uTr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    linear_combination (ε σ * g (affI ε b y) σ α * u α) * sv_sq hε α
  unfold Tfr
  rw [sqrtg_gTr hε, hs]
  simp only [uTr]; ring

theorem Ucx_gTr (κ lam : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (ν σ : Fin 4) (y : Pt) :
    Ucx κ lam (gTr ε b g) (TTr ε b T) ν σ y = ε ν * ε σ * Ucx κ lam g T ν σ (affI ε b y) := by
  simp only [Ucx, TTr, t1_gTr hε, t2_gTr hε]; ring

theorem U16_gTr (κ lam ρ₀ : ℝ) (u : Fin 4 → ℝ) (ν σ : Fin 4) (y : Pt) :
    U16 κ lam ρ₀ (gTr ε b g) (uTr ε u) ν σ y = ε ν * ε σ * U16 κ lam ρ₀ g u ν σ (affI ε b y) := by
  unfold U16
  rw [Tfr_gTr hε, t1_gTr hε, t2_gTr hε]; ring

end Tr

theorem eqDiag : EqDiag := by
  intro κ lam ρ₀ ε b g T u x hε
  have hx := affI_affE hε b x
  refine ⟨by rw [sqrtg_gTr hε, hx], fun ν σ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [t1_gTr hε, hx]
  · rw [t2_gTr hε, hx]
  · rw [Tfr_gTr hε, hx]
  · rw [Ucx_gTr hε, hx]
  · rw [U16_gTr hε, hx]

/-! ## (10), (10a) on the region (8), and the rows of p. 454 -/

theorem sv10 : SignVec eps10 := fun μ => by fin_cases μ <;> simp [eps10]

theorem sv10a : SignVec eps10a := fun μ => by fin_cases μ <;> simp [eps10a]

theorem aff3_10 (ξ : Fin 3 → ℝ) : aff3 eps10 b10 ξ 0 = Real.pi - ξ 0 ∧ aff3 eps10 b10 ξ 1 = Real.pi - ξ 1 ∧
    aff3 eps10 b10 ξ 2 = ξ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [aff3, eps10, b10] <;> ring

theorem aff3_10a (ξ : Fin 3 → ℝ) : aff3 eps10a b10a ξ 0 = Real.pi - ξ 0 ∧ aff3 eps10a b10a ξ 1 = ξ 1 ∧
    aff3 eps10a b10a ξ 2 = 2 * Real.pi - ξ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [aff3, eps10a, b10a] <;> ring

theorem mem_boxPol (ξ : Fin 3 → ℝ) : ξ ∈ boxPol ↔
    (0 < ξ 0 ∧ ξ 0 < Real.pi) ∧ (0 < ξ 1 ∧ ξ 1 < Real.pi) ∧ (0 < ξ 2 ∧ ξ 2 < 2 * Real.pi) := by
  simp only [boxPol, Set.mem_univ_pi, Set.mem_Ioo]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem measurableSet_boxPol : MeasurableSet boxPol := MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem aff3_10_invol : Function.Involutive (aff3 eps10 b10) := by
  intro ξ; funext i
  obtain ⟨a0, a1, a2⟩ := aff3_10 ξ
  obtain ⟨c0, c1, c2⟩ := aff3_10 (aff3 eps10 b10 ξ)
  fin_cases i
  · simp only [Fin.zero_eta, c0, a0]; ring
  · simp only [Fin.mk_one, c1, a1]; ring
  · show aff3 eps10 b10 (aff3 eps10 b10 ξ) 2 = ξ 2
    rw [c2, a2]

theorem aff3_10a_invol : Function.Involutive (aff3 eps10a b10a) := by
  intro ξ; funext i
  obtain ⟨a0, a1, a2⟩ := aff3_10a ξ
  obtain ⟨c0, c1, c2⟩ := aff3_10a (aff3 eps10a b10a ξ)
  fin_cases i
  · simp only [Fin.zero_eta, c0, a0]; ring
  · simp only [Fin.mk_one, c1, a1]
  · show aff3 eps10a b10a (aff3 eps10a b10a ξ) 2 = ξ 2
    rw [c2, a2]; ring

theorem maps10 : Set.MapsTo (aff3 eps10 b10) boxPol boxPol := by
  intro ξ hξ
  rw [mem_boxPol] at hξ ⊢
  obtain ⟨a0, a1, a2⟩ := aff3_10 ξ
  rw [a0, a1, a2]
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2⟩ := hξ
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h2⟩

theorem maps10a : Set.MapsTo (aff3 eps10a b10a) boxPol boxPol := by
  intro ξ hξ
  rw [mem_boxPol] at hξ ⊢
  obtain ⟨a0, a1, a2⟩ := aff3_10a ξ
  rw [a0, a1, a2]
  obtain ⟨⟨h0, h0'⟩, h1, ⟨h2, h2'⟩⟩ := hξ
  exact ⟨⟨by linarith, by linarith⟩, h1, ⟨by linarith, by linarith⟩⟩

theorem bij10 : Set.BijOn (aff3 eps10 b10) boxPol boxPol :=
  Set.InvOn.bijOn ⟨fun ξ _ => aff3_10_invol ξ, fun ξ _ => aff3_10_invol ξ⟩ maps10 maps10

theorem bij10a : Set.BijOn (aff3 eps10a b10a) boxPol boxPol :=
  Set.InvOn.bijOn ⟨fun ξ _ => aff3_10a_invol ξ, fun ξ _ => aff3_10a_invol ξ⟩ maps10a maps10a

theorem mp_line {e : ℝ} (he : e = 1 ∨ e = -1) (c : ℝ) :
    MeasurePreserving (fun s : ℝ => e * s + c) volume volume := by
  rcases he with rfl | rfl
  · simpa only [one_mul] using measurePreserving_add_right volume c
  · have h := (measurePreserving_add_right volume c).comp (Measure.measurePreserving_neg volume)
    simpa only [Function.comp_def, neg_one_mul] using h

theorem mp_aff3 {ε : Fin 4 → ℝ} (hε : SignVec ε) (b : Fin 4 → ℝ) :
    MeasurePreserving (aff3 ε b) volume volume :=
  measurePreserving_pi (fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => volume)
    (f := fun i s => ε (Fin.castSucc i) * s + b (Fin.castSucc i)) (fun _ => mp_line (hε _) _)

theorem me_aff3 {ε b : Fin 4 → ℝ} (hε : SignVec ε) (hinv : Function.Involutive (aff3 ε b)) :
    MeasurableEmbedding (aff3 ε b) :=
  (MeasurableEquiv.mk (Function.Involutive.toPerm _ hinv) (mp_aff3 hε b).measurable
    (mp_aff3 hε b).measurable).measurableEmbedding

/-- J′_σ = ε_σ J_σ over the region (8), for an involutive x′ = εx + b with ε₄ = 1 that maps it onto itself and acts
on the slice through its spatial part. -/
theorem jsig_aff {ε b : Fin 4 → ℝ} (hε : SignVec ε) (hinv : Function.Involutive (aff3 ε b))
    (hmap : Set.MapsTo (aff3 ε b) boxPol boxPol) (hpt : ∀ ξ t, affI ε b (pt3 ξ t) = pt3 (aff3 ε b ξ) t)
    (h3 : ε 3 = 1) (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4)
    (t : ℝ) :
    Jsig (Ucx κ lam (gTr ε b g) (TTr ε b T)) boxPol σ t = ε σ * Jsig (Ucx κ lam g T) boxPol σ t := by
  have hpre : aff3 ε b ⁻¹' boxPol = boxPol := by
    ext ξ; constructor
    · intro h; have := hmap (Set.mem_preimage.1 h); rwa [hinv ξ] at this
    · intro h; exact hmap h
  simp only [Jsig, JN, Ucx_gTr hε, hpt, h3, one_mul]
  rw [integral_const_mul]
  arith_congr
  conv_lhs => rw [← hpre]
  exact (mp_aff3 hε b).setIntegral_preimage_emb (me_aff3 hε hinv) (fun ξ => Ucx κ lam g T 3 σ (pt3 ξ t)) boxPol

theorem pt3_10 (ξ : Fin 3 → ℝ) (t : ℝ) : affI eps10 b10 (pt3 ξ t) = pt3 (aff3 eps10 b10 ξ) t := by
  obtain ⟨a0, a1, a2⟩ := aff3_10 ξ
  rw [show pt3 (aff3 eps10 b10 ξ) t = ![Real.pi - ξ 0, Real.pi - ξ 1, ξ 2, t] by simp only [pt3, a0, a1, a2]]
  funext μ; fin_cases μ <;> simp [affI, pt3, eps10, b10]

theorem pt3_10a (ξ : Fin 3 → ℝ) (t : ℝ) : affI eps10a b10a (pt3 ξ t) = pt3 (aff3 eps10a b10a ξ) t := by
  obtain ⟨a0, a1, a2⟩ := aff3_10a ξ
  rw [show pt3 (aff3 eps10a b10a ξ) t = ![Real.pi - ξ 0, ξ 1, 2 * Real.pi - ξ 2, t] by simp only [pt3, a0, a1, a2]]
  funext μ; fin_cases μ <;> simp [affI, pt3, eps10a, b10a]

theorem jsig10 (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4) (t : ℝ) :
    Jsig (Ucx κ lam (gTr eps10 b10 g) (TTr eps10 b10 T)) boxPol σ t = eps10 σ * Jsig (Ucx κ lam g T) boxPol σ t :=
  jsig_aff sv10 aff3_10_invol maps10 pt3_10 (by simp [eps10]) κ lam g T σ t

theorem jsig10a (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4)
    (t : ℝ) :
    Jsig (Ucx κ lam (gTr eps10a b10a g) (TTr eps10a b10a T)) boxPol σ t
      = eps10a σ * Jsig (Ucx κ lam g T) boxPol σ t :=
  jsig_aff sv10a aff3_10a_invol maps10a pt3_10a (by simp [eps10a]) κ lam g T σ t

theorem eq11 : Eq11 := by
  refine ⟨bij10, bij10a, fun κ lam g T x => ?_, fun κ lam g T σ t => ⟨jsig10 κ lam g T σ t, jsig10a κ lam g T σ t⟩,
    fun κ lam g T t => ?_⟩
  · have h := eqDiag κ lam 0 eps10 b10 g T 0 x sv10
    exact ⟨by rw [(h.2 3 0).2.2.2.1]; simp [eps10], by rw [(h.2 3 1).2.2.2.1]; simp [eps10]⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [jsig10]; simp [eps10]
    · rw [jsig10]; simp [eps10]
    · rw [jsig10a]; simp [eps10a]
    · rw [jsig10a]; simp [eps10a]

/-! ## The sphere, (13)–(15) and the rotations -/

theorem sq4_polMap (R : ℝ) (ϑ : Fin 3 → ℝ) : sq4 (polMap R ϑ) = R ^ 2 := by
  simp only [sq4, polMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination R ^ 2 * Real.sin (ϑ 0) ^ 2 * Real.sin (ϑ 1) ^ 2 * Real.sin_sq_add_cos_sq (ϑ 2) +
    R ^ 2 * Real.sin (ϑ 0) ^ 2 * Real.sin_sq_add_cos_sq (ϑ 1) + R ^ 2 * Real.sin_sq_add_cos_sq (ϑ 0)

theorem polMap_diff (R : ℝ) : Differentiable ℝ (polMap R) := by
  refine differentiable_pi.2 fun k => ?_
  fin_cases k <;> simp [polMap] <;> fun_prop

/-- The derivative of (13) along v. -/
noncomputable def dPol (R : ℝ) (ϑ v : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![-R * Real.sin (ϑ 0) * v 0,
    R * (Real.cos (ϑ 0) * Real.cos (ϑ 1) * v 0 - Real.sin (ϑ 0) * Real.sin (ϑ 1) * v 1),
    R * (Real.cos (ϑ 0) * Real.sin (ϑ 1) * Real.cos (ϑ 2) * v 0
      + Real.sin (ϑ 0) * Real.cos (ϑ 1) * Real.cos (ϑ 2) * v 1
      - Real.sin (ϑ 0) * Real.sin (ϑ 1) * Real.sin (ϑ 2) * v 2),
    R * (Real.cos (ϑ 0) * Real.sin (ϑ 1) * Real.sin (ϑ 2) * v 0
      + Real.sin (ϑ 0) * Real.cos (ϑ 1) * Real.sin (ϑ 2) * v 1
      + Real.sin (ϑ 0) * Real.sin (ϑ 1) * Real.cos (ϑ 2) * v 2)]

theorem fderiv_polMap (R : ℝ) (ϑ v : Fin 3 → ℝ) : fderiv ℝ (polMap R) ϑ v = dPol R ϑ v := by
  have hline : HasDerivAt (fun s : ℝ => ϑ + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ϑ
  have h1 : HasDerivAt (fun s : ℝ => polMap R (ϑ + s • v)) (fderiv ℝ (polMap R) ϑ v) 0 :=
    (polMap_diff R ϑ).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hl : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => ϑ i + s * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (ϑ i)
  have h2 : HasDerivAt (fun s : ℝ => polMap R (ϑ + s • v)) (dPol R ϑ v) 0 := by
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · convert ((hl 0).cos.const_mul R) using 1
      · funext s; simp [polMap]
      · simp [dPol]; ring
    · convert (((hl 0).sin.const_mul R).mul (hl 1).cos) using 1
      · funext s; simp [polMap]
      · simp [dPol]; ring
    · convert ((((hl 0).sin.const_mul R).mul (hl 1).sin).mul (hl 2).cos) using 1
      · funext s; simp [polMap]
      · simp [dPol]; ring
    · convert ((((hl 0).sin.const_mul R).mul (hl 1).sin).mul (hl 2).sin) using 1
      · funext s; simp [polMap]
      · simp [dPol]; ring
  exact h1.unique h2

theorem sq4_dPol (R : ℝ) (ϑ v : Fin 3 → ℝ) : sq4 (dPol R ϑ v) = dsPol R ϑ v := by
  simp only [sq4, dPol, dsPol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring_nf
  simp only [Real.cos_sq']
  ring

theorem sq4_rot12 (s : ℝ) (w : Fin 4 → ℝ) : sq4 (rot12 s *ᵥ w) = sq4 w := by
  simp [sq4, rot12, mulVec, dotProduct, Fin.sum_univ_four]
  linear_combination (w 0 ^ 2 + w 1 ^ 2) * Real.sin_sq_add_cos_sq (s * Real.pi)

theorem sq4_rot14 (s : ℝ) (w : Fin 4 → ℝ) : sq4 (rot14 s *ᵥ w) = sq4 w := by
  simp [sq4, rot14, mulVec, dotProduct, Fin.sum_univ_four]
  linear_combination (w 0 ^ 2 + w 3 ^ 2) * Real.sin_sq_add_cos_sq (s * Real.pi)

theorem fderiv_mulVec_polMap (M : Matrix (Fin 4) (Fin 4) ℝ) (R : ℝ) (ϑ v : Fin 3 → ℝ) :
    fderiv ℝ (fun θ => M *ᵥ polMap R θ) ϑ v = M *ᵥ dPol R ϑ v := by
  let A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
  have hA : ∀ w, A w = M *ᵥ w := fun w => rfl
  have h : HasFDerivAt (fun θ => M *ᵥ polMap R θ) (A.comp (fderiv ℝ (polMap R) ϑ)) ϑ :=
    A.hasFDerivAt.comp ϑ (polMap_diff R ϑ).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, hA, fderiv_polMap]

theorem rot12_cont : Continuous rot12 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [rot12] <;> fun_prop

theorem rot14_cont : Continuous rot14 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [rot14] <;> fun_prop

theorem rot12_orth (s : ℝ) : (rot12 s)ᵀ * rot12 s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot12, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | linear_combination Real.sin_sq_add_cos_sq (s * Real.pi) | ring

theorem rot14_orth (s : ℝ) : (rot14 s)ᵀ * rot14 s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot14, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | linear_combination Real.sin_sq_add_cos_sq (s * Real.pi) | ring

theorem eqSph454 : EqSph454 := by
  intro R _
  refine ⟨sq4_polMap R, fun ϑ v => by rw [fderiv_polMap, sq4_dPol], fun ϑ v t => ?_, ⟨?_, ?_, ?_, ?_, rot12_cont,
    rot14_cont⟩, fun s => ⟨rot12_orth s, rot14_orth s⟩, fun s ϑ v => ⟨?_, ?_, ?_, ?_⟩, fun ϑ => ?_, fun ϑ => ?_⟩
  · simp [dsPol, gPol, pt3, Fin.sum_univ_three, diagonal_apply]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rot12, M14]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rot14, M15]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rot12]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rot14]
  · rw [sq4_rot12, sq4_polMap]
  · rw [fderiv_mulVec_polMap, sq4_rot12, sq4_dPol]
  · rw [sq4_rot14, sq4_polMap]
  · rw [fderiv_mulVec_polMap, sq4_rot14, sq4_dPol]
  · obtain ⟨a0, a1, a2⟩ := aff3_10 ϑ
    funext k; fin_cases k <;> simp [polMap, M14, mulVec, dotProduct, Fin.sum_univ_four, a0, a1, a2]
  · obtain ⟨a0, a1, a2⟩ := aff3_10a ϑ
    funext k; fin_cases k <;> simp [polMap, M15, mulVec, dotProduct, Fin.sum_univ_four, a0, a1, a2]

/-! ## J₁ = J₂ = J₃ = 0 -/

theorem eqMom455_of (h4 : Eq4) (h5 : Eq5) : EqMom455 := by
  refine ⟨?_, fun R => ⟨?_, ?_, ?_, ?_⟩, fun κ lam ρ₀ R hR hκ => ?_⟩
  · intro κ lam g T U'' I ε b σ t₁ t₂ hεb hσ hI hIc h1 h2 hU hU'' e1 e2 t ht
    have hΩ := measurableSet_boxPol
    have hJ1 : Jsig (Ucx κ lam g T) boxPol σ t₁ = Jsig (Ucx κ lam (gTr ε b g) (TTr ε b T)) boxPol σ t₂ :=
      h5.1 _ _ U'' boxPol I σ t₁ t₂ hΩ hI hIc h1 h2 hU'' e1 e2
    have hJ2 : Jsig (Ucx κ lam (gTr ε b g) (TTr ε b T)) boxPol σ t₂ = ε σ * Jsig (Ucx κ lam g T) boxPol σ t₂ := by
      rcases hεb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact jsig10 κ lam g T σ t₂
      · exact jsig10a κ lam g T σ t₂
    have hJ3 := h4 _ _ _ σ hΩ hI hIc hU t₂ h2 t₁ h1
    have hJ4 := h4 _ _ _ σ hΩ hI hIc hU t ht t₁ h1
    rw [hσ, hJ3] at hJ2
    rw [hJ4]; linarith
  · funext x; ext μ ν; rw [gTr_apply]
    fin_cases μ <;> fin_cases ν <;> simp [gPol, eps10, b10, affI]
  · funext x; ext μ ν; rw [gTr_apply]
    fin_cases μ <;> fin_cases ν <;> simp [gPol, eps10a, b10a, affI]
  · funext μ; fin_cases μ <;> simp [uTr, eps10, uRest]
  · funext μ; fin_cases μ <;> simp [uTr, eps10a, uRest]
  · have hz : ∀ x : Pt, 0 < x 0 → x 0 < Real.pi → 0 < x 1 → x 1 < Real.pi → ∀ i : Fin 4, i ≠ 3 →
        U16 κ lam ρ₀ (gPol R) uRest 3 i x = 0 := by
      intro x a0 a1 b0 b1 i hi
      rw [U16_pol hR hκ ⟨a0, a1, b0, b1⟩ i 3]
      fin_cases i <;> simp [Upol, arr17, arr18, arr20] at hi ⊢
    refine ⟨hz, fun i t hi => ?_⟩
    have : ∫ ξ in boxPol, U16 κ lam ρ₀ (gPol R) uRest 3 i (pt3 ξ t) = ∫ ξ in boxPol, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_boxPol fun ξ hξ => by
        rw [mem_boxPol] at hξ
        exact hz _ (by simpa [pt3] using hξ.1.1) (by simpa [pt3] using hξ.1.2) (by simpa [pt3] using hξ.2.1.1)
          (by simpa [pt3] using hξ.2.1.2) i hi
    rw [Jsig, JN, this, integral_zero]

end PartB

/-- `EqMom455` from `Eq4` and `Eq5`. -/
theorem eqMom455 : EqMom455 := eqMom455_of eq4 eq5

/-! ## Part C: the two charts -/

section PartC

open Matrix Finset MeasureTheory Filter Topology Set
open Einstein1915.Nov4 (Pt pd)

theorem pt3_boxP {ξ : Fin 3 → ℝ} (hξ : ξ ∈ boxPol) (t : ℝ) : pt3 ξ t ∈ boxP := by
  rw [mem_boxPol] at hξ
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, _⟩ := hξ
  exact ⟨by simpa [pt3] using a0, by simpa [pt3] using a1, by simpa [pt3] using b0, by simpa [pt3] using b1⟩

theorem continuous_pt3 (t : ℝ) : Continuous fun ξ : Fin 3 → ℝ => pt3 ξ t := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> simp [pt3] <;> fun_prop

theorem integrableOn_boxPol_of_cont {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) : IntegrableOn f boxPol := by
  have hsub : boxPol ⊆ Set.Icc (0 : Fin 3 → ℝ) ![Real.pi, Real.pi, 2 * Real.pi] := by
    intro ξ hξ
    simp only [boxPol, Set.mem_univ_pi, Set.mem_Ioo] at hξ
    exact ⟨fun i => (hξ i).1.le, fun i => (hξ i).2.le⟩
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub

theorem spdiv_eq (U : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4) (x : Pt) :
    SpDiv U σ x = pd (U 0 σ) 0 x + pd (U 1 σ) 1 x + pd (U 2 σ) 2 x := by
  rw [SpDiv, Fin.sum_univ_three]; rfl

theorem differentiable_Upol (κ lam ρ₀ R : ℝ) (σ ν : Fin 4) :
    Differentiable ℝ (fun z => Upol κ lam ρ₀ R z σ ν) := by
  fin_cases σ <;> fin_cases ν <;> simp [Upol, arr17, arr18, arr20, sgPol] <;> fun_prop

section Pol

variable {κ lam ρ₀ R : ℝ}

theorem diff_U16_pol (hR : 0 < R) (hκ : κ ≠ 0) {x : Pt} (hx : x ∈ boxP) (ν σ : Fin 4) :
    DifferentiableAt ℝ (U16 κ lam ρ₀ (gPol R) uRest ν σ) x :=
  (differentiable_Upol κ lam ρ₀ R σ ν x).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_boxP.mem_nhds hx) fun _ hz => U16_pol hR hκ hz σ ν)

theorem d4_U16_pol (hR : 0 < R) (hκ : κ ≠ 0) {x : Pt} (hx : x ∈ boxP) (σ : Fin 4) :
    pd (U16 κ lam ρ₀ (gPol R) uRest 3 σ) 3 x = 0 :=
  (pd_U16_pol hR hκ hx σ 3 3).trans (d3_pol κ lam ρ₀ R x σ)

/-- The chart (7) on the region (8) meets `IntLaw` for every σ, at all times. -/
theorem intLaw_pol (hR : 0 < R) (hκ : κ ≠ 0) (hl : lam * R ^ 2 = 1) (σ : Fin 4) :
    IntLaw (U16 κ lam ρ₀ (gPol R) uRest) boxPol Set.univ σ := by
  have h9 := ((eq9_457 κ lam ρ₀ R hR hκ).2.2.2.2.2 hl).1
  have hsp : ∀ ξ ∈ boxPol, ∀ t, SpDiv (U16 κ lam ρ₀ (gPol R) uRest) σ (pt3 ξ t) = 0 := by
    intro ξ hξ t
    obtain ⟨a0, a1, b0, b1⟩ := pt3_boxP hξ t
    rw [spdiv_eq]; exact (h9 _ σ a0 a1 b0 b1).2
  have hd3 : ∀ ξ ∈ boxPol, ∀ t, pd (U16 κ lam ρ₀ (gPol R) uRest 3 σ) 3 (pt3 ξ t) = 0 :=
    fun ξ hξ t => d4_U16_pol hR hκ (pt3_boxP hξ t) σ
  refine ⟨fun ξ hξ t _ => ⟨fun ν => diff_U16_pol hR hκ (pt3_boxP hξ t) ν σ, ?_⟩, fun t _ => ⟨?_, ?_⟩, ?_, ?_,
    fun _ => 0, integrableOn_zero, ?_⟩
  · obtain ⟨a0, a1, b0, b1⟩ := pt3_boxP hξ t
    exact (h9 _ σ a0 a1 b0 b1).1
  · exact integrableOn_zero.congr_fun (fun ξ hξ => (hsp ξ hξ t).symm) measurableSet_boxPol
  · rw [setIntegral_congr_fun measurableSet_boxPol (fun ξ hξ => hsp ξ hξ t), integral_zero]
  · intro t _
    exact (integrableOn_boxPol_of_cont
      ((differentiable_Upol κ lam ρ₀ R σ 3).continuous.comp (continuous_pt3 t))).congr_fun
      (fun ξ hξ => (U16_pol hR hκ (pt3_boxP hξ t) σ 3).symm) measurableSet_boxPol
  · intro t _
    exact (aestronglyMeasurable_const (b := (0 : ℝ))).congr (by
      filter_upwards [ae_restrict_mem measurableSet_boxPol] with ξ hξ
      exact (hd3 ξ hξ t).symm)
  · intro ξ hξ t _
    simp [hd3 ξ hξ t]

/-- J₄ = ρ₀V in the chart (7). -/
theorem jsig_pol (hR : 0 < R) (hκ : 0 < κ) (hl : lam / κ = ρ₀ / 2) (hρ : ρ₀ / 2 = 1 / (R ^ 2 * κ)) (t : ℝ) :
    Jsig (U16 κ lam ρ₀ (gPol R) uRest) boxPol 3 t = ρ₀ * (2 * Real.pi ^ 2 * R ^ 3) := by
  have hκ' := hκ.ne'
  have e1 : ∫ ξ in boxPol, U16 κ lam ρ₀ (gPol R) uRest 3 3 (pt3 ξ t)
      = ∫ ξ in boxPol, ∏ i, (![cA ((ρ₀ + lam / κ) * R ^ 3) (-(R / κ)), Real.sin, fun _ => 1] : Fin 3 → ℝ → ℝ) i
          (ξ i) := by
    refine setIntegral_congr_fun measurableSet_boxPol fun ξ hξ => ?_
    have h33 := congrFun (Upol_33 κ lam ρ₀ R) (pt3 ξ t)
    beta_reduce at h33
    rw [U16_pol hR hκ' (pt3_boxP hξ t) 3 3, h33, Fin.prod_univ_three]
    simp [pt3]
  have e2 : ∫ ξ in boxPol, ∏ i, (![cA ((ρ₀ + lam / κ) * R ^ 3) (-(R / κ)), Real.sin, fun _ => 1] :
        Fin 3 → ℝ → ℝ) i (ξ i)
      = ∏ i, ∫ x in Set.Ioo 0 (![Real.pi, Real.pi, 2 * Real.pi] i),
          (![cA ((ρ₀ + lam / κ) * R ^ 3) (-(R / κ)), Real.sin, fun _ => 1] : Fin 3 → ℝ → ℝ) i x := by
    rw [boxPol, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  have hio : ∀ (F : ℝ → ℝ) (b : ℝ), 0 ≤ b → ∫ x in Set.Ioo 0 b, F x = ∫ x in (0 : ℝ)..b, F x :=
    fun F b hb => by rw [intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  have I0 : ∫ x in Set.Ioo 0 Real.pi, cA ((ρ₀ + lam / κ) * R ^ 3) (-(R / κ)) x
      = ((ρ₀ + lam / κ) * R ^ 3 - R / κ) * (Real.pi / 2) := by
    rw [hio _ _ Real.pi_pos.le]
    simp only [cA]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      int_sin_sq_pi, int_cos_sq_pi]
    · ring
    · exact (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    · exact (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  have I1 : ∫ x in Set.Ioo 0 Real.pi, Real.sin x = 2 := by rw [hio _ _ Real.pi_pos.le, int_sin_pi]
  have I2 : ∫ _ in Set.Ioo 0 (2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
    rw [hio _ _ (by positivity), intervalIntegral.integral_const]; simp
  have h2 : ρ₀ * (R ^ 2 * κ) = 1 * 2 := (div_eq_div_iff two_ne_zero (by positivity)).1 hρ
  have hk : R / κ = ρ₀ * R ^ 3 / 2 := by
    rw [div_eq_iff hκ']; linear_combination (-(R / 2)) * h2
  rw [Jsig, JN, e1, e2, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [I0, I1, I2, hl, hk]
  ring

end Pol

section Nach

variable {κ lam ρ₀ R : ℝ}

/-- The chart of the Nachtrag on ℝ³ meets `IntLaw` for every σ, at all times. -/
theorem intLaw_nach (hR : 0 < R) (hκ : 0 < κ) (hl : lam / κ = ρ₀ / 2) (hρ : ρ₀ / 2 = 1 / (R ^ 2 * κ))
    (hlR : lam * R ^ 2 = 1) (σ : Fin 4) :
    IntLaw (U16 κ lam ρ₀ (gNach R) uRest) Set.univ Set.univ σ := by
  have hR' := hR.ne'
  have hκ' := hκ.ne'
  have hF := eqFlux459 κ lam ρ₀ R hR hκ' hlR
  have hd3 : ∀ x, pd (U16 κ lam ρ₀ (gNach R) uRest 3 σ) 3 x = 0 := fun x => div3_nach hR' hκ' x σ
  have hdiff : ∀ ν x, DifferentiableAt ℝ (U16 κ lam ρ₀ (gNach R) uRest ν σ) x := by
    intro ν x
    have e : U16 κ lam ρ₀ (gNach R) uRest ν σ = fun z => NN κ lam ρ₀ R ν σ z / wN R z ^ 3 :=
      funext fun z => U16_nach hR' hκ' z ν σ
    have hd3' : DifferentiableAt ℝ (fun z => wN R z ^ 3) x := (differentiableAt_wN R x).pow 3
    rw [e]
    change DifferentiableAt ℝ (fun z => NN κ lam ρ₀ R ν σ z * (wN R z ^ 3)⁻¹) x
    exact (differentiableAt_NN κ lam ρ₀ R x ν σ).mul (hd3'.inv (pow_ne_zero 3 (wN_pos R x).ne'))
  have hsp : ∀ x, SpDiv (U16 κ lam ρ₀ (gNach R) uRest) σ x = 0 := fun x => by
    rw [spdiv_eq]; exact hF.2.1 x σ
  refine ⟨fun ξ _ t _ => ⟨fun ν => hdiff ν _, hF.1 _ σ⟩, fun t _ => ⟨?_, ?_⟩, fun t _ => ?_, fun t _ => ?_,
    fun _ => 0, integrableOn_zero, fun ξ _ t _ => by simp [hd3]⟩
  · simp only [hsp]; exact integrableOn_zero
  · simp only [hsp, integral_zero]
  · by_cases h3 : σ = 3
    · subst h3
      exact integrableOn_univ.2 (eqNachE459 κ lam ρ₀ R t hR hκ hl hρ).2.2.2.2.2.2.1
    · have h0 : ∀ x, U16 κ lam ρ₀ (gNach R) uRest 3 σ x = 0 := fun x => U16_nach_3i hR' hκ' x σ h3
      simp only [h0]; exact integrableOn_zero
  · simp only [hd3]; exact aestronglyMeasurable_const

end Nach

theorem eq453main : Eq453main := by
  intro κ lam ρ₀ R hR hκ hl hρ
  have hκ' := hκ.ne'
  have h2 : ρ₀ * (R ^ 2 * κ) = 1 * 2 := (div_eq_div_iff two_ne_zero (by positivity)).1 hρ
  have hlam : lam = ρ₀ / 2 * κ := by rw [← hl, div_mul_cancel₀ lam hκ']
  have hlR : lam * R ^ 2 = 1 := by rw [hlam]; linear_combination (1 / 2) * h2
  have hρ0 : 0 < ρ₀ := by
    have : 0 < 1 / (R ^ 2 * κ) := by positivity
    linarith
  exact ⟨fun σ => intLaw_pol hR hκ' hlR σ, fun σ => intLaw_nach hR hκ hl hρ hlR σ, jsig_pol hR hκ hl hρ,
    fun t => (eqNachE459 κ lam ρ₀ R t hR hκ hl hρ).2.2.2.2.2.2.2, mul_pos hρ0 (by positivity)⟩

end PartC

/-! ## Part D: (23) -/

section PartD

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd ΓJ brJ dlow gd ΓJ_symm compatJ ΓJ_jet gd_symm' inv_symm pd_eq_of_eventuallyEq
  pd_const pd_add pd_sub pd_mul pd_neg pd_const_mul pd_sum)
open Einstein1916.Grundlage (sqrtg chr23 gup gup_apply gup_symm chr23_eq_chr)

/-! ## EqJet23 (A): the derivative at a jet -/

theorem chrG_line (G : Matrix (Fin 4) (Fin 4) ℝ) (D E : Fin 4 → Fin 4 → Fin 4 → ℝ) (ε : ℝ) (μ ν α : Fin 4) :
    chrG G (fun α μ ν => D α μ ν + ε * E α μ ν) μ ν α = -(ΓJ G D μ ν α + ε * ΓJ G E μ ν α) := by
  rw [chrG, ΓJ_line]

theorem hasDerivAt_PG_line (G : Matrix (Fin 4) (Fin 4) ℝ) (D E : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    HasDerivAt (fun ε : ℝ => PG G (fun α μ ν => D α μ ν + ε * E α μ ν))
      (∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * (ΓJ G E μ α β * ΓJ G D ν β α + ΓJ G D μ α β * ΓJ G E ν β α
        - ΓJ G E μ ν α * ΓJ G D α β β - ΓJ G D μ ν α * ΓJ G E α β β)) 0 := by
  have hc : ∀ μ ν α, HasDerivAt (fun ε : ℝ => -(ΓJ G D μ ν α + ε * ΓJ G E μ ν α)) (-ΓJ G E μ ν α) 0 :=
    fun μ ν α => by
      have h2 := (((hasDerivAt_id' (0 : ℝ)).mul_const (ΓJ G E μ ν α)).const_add (ΓJ G D μ ν α)).fun_neg
      rw [one_mul] at h2
      exact h2
  have h := HasDerivAt.fun_sum (u := univ) fun μ _ => HasDerivAt.fun_sum (u := univ) fun ν _ =>
    HasDerivAt.fun_sum (u := univ) fun α _ => HasDerivAt.fun_sum (u := univ) fun β _ =>
      (((hc μ α β).fun_mul (hc ν β α)).fun_sub ((hc μ ν α).fun_mul (hc α β β))).const_mul (G μ ν)
  have e : (fun ε : ℝ => PG G (fun α μ ν => D α μ ν + ε * E α μ ν)) = fun ε : ℝ => ∑ μ, ∑ ν, ∑ α, ∑ β,
      G μ ν * ((-(ΓJ G D μ α β + ε * ΓJ G E μ α β)) * (-(ΓJ G D ν β α + ε * ΓJ G E ν β α))
        - (-(ΓJ G D μ ν α + ε * ΓJ G E μ ν α)) * (-(ΓJ G D α β β + ε * ΓJ G E α β β))) := by
    funext ε
    simp only [PG, chrG_line]
  rw [e]
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun β _ => ?_
  ring

/-- dGg through Γ = ΓJ (leg 3's Γ^α_μν = −{μν, α}). -/
theorem dGg_eq (κ : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν α : Fin 4) :
    dGg κ G D μ ν α = sG G / κ * ((ΓJ G D μ ν α
      - 1 / 2 * ((∑ β, ΓJ G D μ β β) * dl α ν + (∑ β, ΓJ G D ν β β) * dl α μ))
      - 1 / 2 * G⁻¹ μ ν * ((∑ ρ, ∑ τ, G ρ τ * ΓJ G D ρ τ α) - ∑ ρ, G ρ α * ∑ β, ΓJ G D ρ β β)) := by
  simp only [dGg, chrG, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Σ_μν g^{μν} X_μν^α = Y^α. -/
theorem trace_X (G : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (hG : ∀ a b, G a b = G b a)
    (α : Fin 4) :
    ∑ μ, ∑ ν, G μ ν * (Γ μ ν α - 1 / 2 * ((∑ β, Γ μ β β) * dl α ν + (∑ β, Γ ν β β) * dl α μ))
      = (∑ ρ, ∑ τ, G ρ τ * Γ ρ τ α) - ∑ ρ, G ρ α * ∑ β, Γ ρ β β := by
  obtain ⟨g10, g20, g30, g21, g31, g32⟩ := Einstein1915.Nov4.canon G hG
  fin_cases α <;> simp [Fin.sum_univ_four, dl, g10, g20, g30, g21, g31, g32] <;> ring

theorem eqJet23_jet (κ lam : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (D E : Fin 4 → Fin 4 → Fin 4 → ℝ) (_hκ : κ ≠ 0)
    (hG : G.det < 0) (hGs : ∀ μ ν, G μ ν = G ν μ) (hD : ∀ α μ ν, D α μ ν = D α ν μ)
    (hE : ∀ α μ ν, E α μ ν = E α ν μ) :
    HasDerivAt (fun ε : ℝ => GsG κ lam G (fun α μ ν => D α μ ν + ε * E α μ ν))
      (∑ α, ∑ μ, ∑ ν, dGg κ G D μ ν α * E α μ ν) 0 := by
  have hdet : G.det ≠ 0 := hG.ne
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hdet
  have hGis := inv_symm hGs
  have hP := hasDerivAt_PG_line G D E
  have hS := ((hP.const_mul (sG G)).const_mul (1 / κ)).add_const (2 * lam / κ * sG G)
  refine hS.congr_deriv ?_
  rw [Einstein1918.Energiesatz.alg19a G (ΓJ G D) (ΓJ G E) hGs (ΓJ_symm _ _ hD) (ΓJ_symm _ _ hE)]
  have hcomp : ∀ α μ ν, ∑ ρ, (ΓJ G E α ρ μ * G ρ ν + ΓJ G E α ρ ν * G μ ρ) = E α μ ν :=
    fun α μ ν => (compatJ G E hdet hGs hE α μ ν).symm
  have h1 : ∀ ρ κ, ∑ τ, G⁻¹ ρ τ * G κ τ = if ρ = κ then 1 else 0 := fun ρ κ => by
    rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul G hu, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun τ _ => by rw [hGs κ τ]
  have h2 : ∀ τ κ, ∑ ρ, G⁻¹ ρ τ * G ρ κ = if τ = κ then 1 else 0 := fun τ κ => by
    rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul G hu, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun ρ _ => by rw [hGis ρ τ]
  have htr : ∀ α, ∑ β, ΓJ G E α β β = 1 / 2 * ∑ ρ, ∑ τ, G⁻¹ ρ τ * E α ρ τ := fun α => by
    have h := Einstein1918.Energiesatz.trace_compat G G⁻¹ (ΓJ G E) α h1 h2
    simp only [hcomp] at h
    rw [h]; ring
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [hcomp, htr, dGg_eq]
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → Fin 4 → ℝ, ∀ μ ν, X μ ν = ΓJ G D μ ν α
      - 1 / 2 * ((∑ β, ΓJ G D μ β β) * dl α ν + (∑ β, ΓJ G D ν β β) * dl α μ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ ρ, ∑ τ, G⁻¹ ρ τ * E α ρ τ := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = (∑ ρ, ∑ τ, G ρ τ * ΓJ G D ρ τ α) - ∑ ρ, G ρ α * ∑ β, ΓJ G D ρ β β :=
    ⟨_, rfl⟩
  have hY : ∑ μ, ∑ ν, G μ ν * X μ ν = Y := by
    simp only [hX, hYd]; exact trace_X G (ΓJ G D) hGs α
  simp only [← hX, ← hT, ← hYd]
  have A : ∑ μ, ∑ ν, X μ ν * (E α μ ν - G μ ν * (1 / 2 * T))
      = (∑ μ, ∑ ν, X μ ν * E α μ ν) - 1 / 2 * T * ∑ μ, ∑ ν, G μ ν * X μ ν := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  have B : ∑ μ, ∑ ν, sG G / κ * (X μ ν - 1 / 2 * G⁻¹ μ ν * Y) * E α μ ν
      = sG G / κ * (∑ μ, ∑ ν, X μ ν * E α μ ν) - sG G / κ * (1 / 2 * Y) * T := by
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [A, B, hY]
  ring

theorem dGg_symm (κ : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hGs : ∀ μ ν, G μ ν = G ν μ) (hD : ∀ α μ ν, D α μ ν = D α ν μ) (μ ν α : Fin 4) :
    dGg κ G D μ ν α = dGg κ G D ν μ α := by
  simp only [dGg, chrG]
  rw [ΓJ_symm G D hD μ ν α, inv_symm hGs μ ν]
  ring

/-! ## EqJet23 (B): along a field -/

theorem eqJet23_field (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (hU : IsOpen U)
    (hy : y ∈ U) (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun z => g z μ ν) U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hneg : ∀ z ∈ U, (g z).det < 0) :
    GsG κ lam (gup (g y)) (gupd g y) = Gstar κ lam g y ∧
    ∀ μ ν α, dGg κ (gup (g y)) (gupd g y) μ ν α
      = sqrtg g y * (1 / (2 * κ) * ((∑ β, chr23 g μ β β y) * dl α ν + (∑ β, chr23 g ν β β y) * dl α μ)
        - 1 / κ * chr23 g μ ν α y
        - 1 / (2 * κ) * g y μ ν * ((∑ ρ, gup (g y) ρ α * ∑ β, chr23 g ρ β β y)
          - ∑ ρ, ∑ τ, gup (g y) ρ τ * chr23 g ρ τ α y)) := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hneg z hz).ne
  have hsy := hs y hy
  have hd := (hneg y hy).ne
  have hu : IsUnit (g y).det := isUnit_iff_ne_zero.2 hd
  have hgup : gup (g y) = (g y)⁻¹ := by
    ext μ ν
    rw [gup_apply, inv_symm hsy]
  have hgupi : (gup (g y))⁻¹ = g y := by
    rw [hgup]
    exact Matrix.nonsing_inv_nonsing_inv _ hu
  have hsG : sG (gup (g y)) = sqrtg g y := by rw [sG, hgupi]; rfl
  have hpg : gupd g y = fun c => gd g c y := by
    funext c μ ν
    show pd (fun z => gup (g z) μ ν) c y = gd g c y μ ν
    rw [show (fun z => gup (g z) μ ν) = fun z => (g z)⁻¹ ν μ from funext fun z => gup_apply (g z) μ ν]
    exact gd_symm' hU hs hy c ν μ
  have hchr : ∀ μ ν α, chrG (gup (g y)) (gupd g y) μ ν α = chr23 g μ ν α y := fun μ ν α => by
    rw [chrG, hpg, hgup, ΓJ_jet hU hC1 hs hdet hy, chr23_eq_chr hsy]
    simp only [Einstein1915.Nov4.Γ, neg_neg]
  have hP : PG (gup (g y)) (gupd g y) = Pbr g y := by simp only [PG, Pbr, hchr]
  refine ⟨?_, fun μ ν α => ?_⟩
  · simp only [GsG, Gstar, GstarP, GstarL, hsG, hP]
  · simp only [dGg, hsG, hchr, hgupi]

theorem eqJet23 : EqJet23 :=
  ⟨fun κ lam G D E hκ hG hGs hD hE => ⟨eqJet23_jet κ lam G D E hκ hG hGs hD hE, dGg_symm κ G D hGs hD⟩,
    fun κ lam g U y hU hy hC1 hs hneg => eqJet23_field κ lam g U y hU hy hC1 hs hneg⟩

/-! ## Diagonal fields on an open set -/

theorem diag_symm (d : Fin 4 → ℝ) (μ ν : Fin 4) : Matrix.diagonal d μ ν = Matrix.diagonal d ν μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-! ## (23) in the chart (7) -/

theorem contDiff_gPol (R : ℝ) (μ ν : Fin 4) : ContDiff ℝ 1 (fun z => gPol R z μ ν) := by
  rw [gPol_eq]
  by_cases h : μ = ν
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    fin_cases μ <;> simp [dP] <;> fun_prop
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact contDiff_const

theorem det_gPol {R : ℝ} (hR : 0 < R) {z : Pt} (hz : z ∈ boxP) : (gPol R z).det < 0 := by
  obtain ⟨h0, h1⟩ := boxP_sin hz
  have e : (gPol R z).det = -(R ^ 6 * Real.sin (z 0) ^ 4 * Real.sin (z 1) ^ 2) := by
    simp [gPol, Matrix.det_diagonal, Fin.prod_univ_four]; ring
  rw [e]
  have : 0 < R ^ 6 * Real.sin (z 0) ^ 4 * Real.sin (z 1) ^ 2 := by positivity
  linarith

/-- c + p sin² s + k sin s cos s. -/
noncomputable def triF (c p k s : ℝ) : ℝ := c + p * Real.sin s ^ 2 + k * (Real.sin s * Real.cos s)

/-- Its derivative. -/
noncomputable def triFd (p k t : ℝ) : ℝ := p * (2 * Real.sin t * Real.cos t) + k * (Real.cos t ^ 2 - Real.sin t ^ 2)

/-- u cos s + v sin s + w cos s / sin² s. -/
noncomputable def biF (u v w s : ℝ) : ℝ := u * Real.cos s + v * Real.sin s + w * (Real.cos s / Real.sin s ^ 2)

/-- Its derivative where sin s ≠ 0. -/
noncomputable def biFd (u v w t : ℝ) : ℝ :=
  -(u * Real.sin t) + v * Real.cos t - w * ((Real.sin t ^ 2 + 2 * Real.cos t ^ 2) / Real.sin t ^ 3)

theorem hasDerivAt_triF (c p k t : ℝ) : HasDerivAt (triF c p k) (triFd p k t) t := by
  have h := ((hasDerivAt_const t c).add ((hasDerivAt_sin_sq t).const_mul p)).add
    (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).const_mul k)
  refine h.congr_deriv ?_
  simp only [triFd]; ring

theorem hasDerivAt_biF (u v w : ℝ) {t : ℝ} (ht : Real.sin t ≠ 0) : HasDerivAt (biF u v w) (biFd u v w t) t := by
  have h := (((Real.hasDerivAt_cos t).const_mul u).add ((Real.hasDerivAt_sin t).const_mul v)).add
    (((Real.hasDerivAt_cos t).div ((Real.hasDerivAt_sin t).pow 2) (pow_ne_zero 2 ht)).const_mul w)
  refine h.congr_deriv ?_
  simp only [biFd, Pi.pow_apply]
  push_cast
  field_simp
  ring

/-- S^{aν}_σ of the chart (7), the constant c, index [a][ν][σ]. -/
noncomputable def cP (κ R : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0],
      ![-(R / (2 * κ)), 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![R / κ, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, R / κ]],
    ![![0, 0, 0, 0],
      ![0, 0, R / (2 * κ), 0],
      ![0, R / (2 * κ), 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, -(R / (2 * κ))],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]]]

/-- S^{aν}_σ of the chart (7), the coefficient p of sin², index [a][ν][σ]. -/
noncomputable def pP (κ R : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, -(R / (2 * κ)), 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, R ^ 3 / (2 * κ), 0, 0]]]

/-- S^{aν}_σ of the chart (7), the coefficient k of sin cos, index [a][ν][σ]. -/
noncomputable def kP (κ R : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0],
      ![0, R / κ, 0, 0],
      ![0, 0, R / κ, 0],
      ![0, 0, 0, 2 * R / κ]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, -(R / κ)],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![R ^ 3 / κ, 0, 0, 0]]]

/-- S^{aν}_σ of the chart (7), the coefficient u of cos, index [a][ν][σ]. -/
def uB : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 1, 0, 0],
      ![1, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![1, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 1]],
    ![![0, 0, 0, 0],
      ![0, 0, 1, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 1],
      ![0, 0, 0, 0],
      ![0, 1, 0, 0]]]

/-- S^{aν}_σ of the chart (7), the coefficient v of sin, index [a][ν][σ]. -/
def vB : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![0, 0, 0, 1]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 1],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![1, 0, 0, 0]]]

/-- S^{aν}_σ of the chart (7), the coefficient w of cos/sin², index [a][ν][σ]. -/
def wB : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]]]

/-- S^{aν}_σ of the chart (7) on the open region of (8), in closed form. -/
noncomputable def Spol (κ R : ℝ) (a ν σ : Fin 4) (z : Pt) : ℝ :=
  triF (cP κ R a ν σ) (pP κ R a ν σ) (kP κ R a ν σ) (z 0) * biF (uB a ν σ) (vB a ν σ) (wB a ν σ) (z 1)

set_option maxHeartbeats 1600000 in
theorem S23_pol {κ R : ℝ} (hR : 0 < R) {z : Pt} (hz : z ∈ boxP) (a ν σ : Fin 4) :
    S23 κ (gPol R) a ν σ z = Spol κ R a ν σ z := by
  obtain ⟨h0, h1⟩ := boxP_sin hz
  have hF := (eqJet23_field κ 0 (gPol R) boxP z isOpen_boxP hz (fun μ ν => (contDiff_gPol R μ ν).contDiffOn)
    (fun y _ μ ν => by rw [gPol_eq]; exact diag_symm _ μ ν) (fun y hy => det_gPol hR hy)).2
  simp only [S23, hF]
  simp only [sqrtg_pol hR h1, gup_pol hR.ne' h0.ne' h1.ne', chr23_pol hR.ne' h0.ne' h1.ne']
  fin_cases a <;> fin_cases ν <;> fin_cases σ <;>
    simp [Fin.sum_univ_four, dl, pdP, dP, sgPol, Spol, triF, biF, cP, pP, kP, uB, vB, wB, gPol,
      Matrix.diagonal_apply] <;>
    field_simp <;> first | ring1 | norm_num

theorem pd_Spol (κ R : ℝ) {x : Pt} (h1 : Real.sin (x 1) ≠ 0) (a ν σ c : Fin 4) :
    pd (Spol κ R a ν σ) c x
      = (if c = 0 then triFd (pP κ R a ν σ) (kP κ R a ν σ) (x 0) * biF (uB a ν σ) (vB a ν σ) (wB a ν σ) (x 1)
          else 0)
        + (if c = 1 then triF (cP κ R a ν σ) (pP κ R a ν σ) (kP κ R a ν σ) (x 0)
            * biFd (uB a ν σ) (vB a ν σ) (wB a ν σ) (x 1) else 0) :=
  pd_prod01 (A := triF (cP κ R a ν σ) (pP κ R a ν σ) (kP κ R a ν σ)) (B := biF (uB a ν σ) (vB a ν σ) (wB a ν σ))
    (hasDerivAt_triF _ _ _ _) (hasDerivAt_biF _ _ _ h1) c

theorem rel_lam {κ lam ρ₀ R : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hl : lam / κ = ρ₀ / 2)
    (hr : ρ₀ / 2 = 1 / (R ^ 2 * κ)) : lam = 1 / R ^ 2 ∧ ρ₀ = 2 / (R ^ 2 * κ) := by
  have hρ₀ : ρ₀ = 2 / (R ^ 2 * κ) := by
    rw [show (2 : ℝ) / (R ^ 2 * κ) = 2 * (1 / (R ^ 2 * κ)) by ring, ← hr]; ring
  refine ⟨?_, hρ₀⟩
  have h : lam = ρ₀ / 2 * κ := by rw [← hl, div_mul_cancel₀ lam hκ.ne']
  rw [h, hr]; field_simp

set_option maxHeartbeats 1600000 in
theorem divS_pol {κ lam ρ₀ R : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hl : lam / κ = ρ₀ / 2)
    (hr : ρ₀ / 2 = 1 / (R ^ 2 * κ)) {x : Pt} (hx : x ∈ boxP) (ν σ : Fin 4) :
    ∑ α, pd (fun z => S23 κ (gPol R) α ν σ z) α x = -U16 κ lam ρ₀ (gPol R) uRest ν σ x := by
  obtain ⟨h0, h1⟩ := boxP_sin hx
  have e : ∀ α, pd (fun z => S23 κ (gPol R) α ν σ z) α x = pd (Spol κ R α ν σ) α x := fun α =>
    pd_eq_of_eventuallyEq (Filter.eventually_of_mem (isOpen_boxP.mem_nhds hx) fun z hz => S23_pol hR hz α ν σ) α
  simp only [e, pd_Spol κ R h1.ne', U16_pol hR hκ.ne' hx]
  obtain ⟨hlam, hρ⟩ := rel_lam hR hκ hl hr
  subst hlam hρ
  have hR' := hR.ne'
  have hκ' := hκ.ne'
  have hs1 := h1.ne'
  fin_cases ν <;> fin_cases σ <;>
    simp [Fin.sum_univ_four, triF, triFd, biF, biFd, cP, pP, kP, uB, vB, wB, Upol, arr17, arr18, arr20, sgPol] <;>
    field_simp <;> (try simp only [Real.cos_sq']) <;> ring1

/-! ## (23) in the chart of the Nachtrag -/

open Einstein1915.Nov18 (xs ee pd_xs differentiableAt_xs pd_div_fun pd_pow_fun differentiableAt_div_fun)

theorem contDiff_wN (R : ℝ) : ContDiff ℝ 1 (fun z => wN R z) := by
  unfold wN; fun_prop

theorem contDiff_gNach (R : ℝ) (μ ν : Fin 4) : ContDiff ℝ 1 (fun z => gNach R z μ ν) := by
  have hw : ContDiff ℝ 1 (fun z => -1 / wN R z ^ 2) :=
    contDiff_const.div ((contDiff_wN R).pow 2) fun z => pow_ne_zero 2 (wN_pos R z).ne'
  by_cases h : μ = ν
  · subst h
    fin_cases μ <;> simp [gNach] <;> first | exact hw | exact contDiff_const
  · have : (fun z => gNach R z μ ν) = fun _ => 0 := by
      funext z; exact Matrix.diagonal_apply_ne _ h
    rw [this]; exact contDiff_const

theorem det_gNach_neg (R : ℝ) (z : Pt) : (gNach R z).det < 0 := by
  have hw := wN_pos R z
  have key : (gNach R z).det = -(1 / wN R z ^ 2) ^ 3 := by
    rw [gNach_eq]
    simp only [Matrix.det_diagonal, Fin.prod_univ_four]
    simp [dN]; ring
  rw [key]
  exact neg_neg_of_pos (by positivity)

/-- S^{aν}_σ of the chart of the Nachtrag, in closed form (w the bracket of its line element). -/
noncomputable def Snach (κ R : ℝ) (a ν σ : Fin 4) (z : Pt) : ℝ :=
  1 / (4 * R ^ 2 * κ) * ((dl a ν - dl a 3 * dl ν 3) * (xs z σ / wN R z ^ 2)
    + (dl a σ + 2 * (dl a 3 * dl σ 3)) * (xs z ν / wN R z ^ 2)
    - 2 * (dl ν σ + dl ν 3 * dl σ 3) * (xs z a / wN R z ^ 2)
    - 3 * (dl a 3 * dl ν 3) * (xs z σ / wN R z ^ 4))

set_option maxHeartbeats 1600000 in
theorem S23_nach {κ R : ℝ} (hR : 0 < R) (hκ : κ ≠ 0) (z : Pt) (a ν σ : Fin 4) :
    S23 κ (gNach R) a ν σ z = Snach κ R a ν σ z := by
  have hF := (eqJet23_field κ 0 (gNach R) Set.univ z isOpen_univ (Set.mem_univ z)
    (fun μ ν => (contDiff_gNach R μ ν).contDiffOn) (fun y _ μ ν => by rw [gNach_eq]; exact diag_symm _ μ ν)
    (fun y _ => det_gNach_neg R y)).2
  simp only [S23, hF]
  simp only [sqrtg_nach R z, gup_nach R z, chr23_nach hR.ne' z]
  have hw := (wN_pos R z).ne'
  have hR' := hR.ne'
  fin_cases a <;> fin_cases ν <;> fin_cases σ <;>
    simp [Fin.sum_univ_four, dl, pdN, dN, Snach, xs, gNach, Matrix.diagonal_apply] <;>
    field_simp <;> ring1

theorem differentiableAt_xw (R : ℝ) (x : Pt) (j : Fin 4) (n : ℕ) :
    DifferentiableAt ℝ (fun z => xs z j / wN R z ^ n) x :=
  differentiableAt_div_fun (differentiableAt_xs x j) ((differentiableAt_wN R x).pow n)
    (pow_ne_zero n (wN_pos R x).ne')

theorem pd_xw (R : ℝ) (x : Pt) (j : Fin 4) (n : ℕ) (c : Fin 4) :
    pd (fun z => xs z j / wN R z ^ n) c x
      = (ee j c * wN R x ^ n - xs x j * (n * wN R x ^ (n - 1) * (xs x c / (2 * R ^ 2)))) / (wN R x ^ n) ^ 2 := by
  have hd : DifferentiableAt ℝ (fun z => wN R z ^ n) x := (differentiableAt_wN R x).pow n
  rw [pd_div_fun (differentiableAt_xs x j) hd (pow_ne_zero n (wN_pos R x).ne'),
    pd_xs, pd_pow_fun (differentiableAt_wN R x), pd_wN]

theorem pd_comb (K p q r s R : ℝ) (x : Pt) (j k l c : Fin 4) :
    pd (fun z => K * (p * (xs z j / wN R z ^ 2) + q * (xs z k / wN R z ^ 2) - r * (xs z l / wN R z ^ 2)
      - s * (xs z j / wN R z ^ 4))) c x
    = K * (p * pd (fun z => xs z j / wN R z ^ 2) c x + q * pd (fun z => xs z k / wN R z ^ 2) c x
      - r * pd (fun z => xs z l / wN R z ^ 2) c x - s * pd (fun z => xs z j / wN R z ^ 4) c x) := by
  have d := differentiableAt_xw R x
  have a1 : DifferentiableAt ℝ (fun z => p * (xs z j / wN R z ^ 2)) x := (d j 2).const_mul p
  have a2 : DifferentiableAt ℝ (fun z => q * (xs z k / wN R z ^ 2)) x := (d k 2).const_mul q
  have a3 : DifferentiableAt ℝ (fun z => r * (xs z l / wN R z ^ 2)) x := (d l 2).const_mul r
  have a4 : DifferentiableAt ℝ (fun z => s * (xs z j / wN R z ^ 4)) x := (d j 4).const_mul s
  have b1 : DifferentiableAt ℝ (fun z => p * (xs z j / wN R z ^ 2) + q * (xs z k / wN R z ^ 2)) x := a1.add a2
  have b2 : DifferentiableAt ℝ (fun z => p * (xs z j / wN R z ^ 2) + q * (xs z k / wN R z ^ 2)
      - r * (xs z l / wN R z ^ 2)) x := b1.sub a3
  have b3 : DifferentiableAt ℝ (fun z => p * (xs z j / wN R z ^ 2) + q * (xs z k / wN R z ^ 2)
      - r * (xs z l / wN R z ^ 2) - s * (xs z j / wN R z ^ 4)) x := b2.sub a4
  rw [pd_const_mul b3, pd_sub b2 a4, pd_sub b1 a3, pd_add a1 a2, pd_const_mul (d j 2), pd_const_mul (d k 2),
    pd_const_mul (d l 2), pd_const_mul (d j 4)]

set_option maxHeartbeats 3200000 in
theorem divS_nach {κ lam ρ₀ R : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hl : lam / κ = ρ₀ / 2)
    (hr : ρ₀ / 2 = 1 / (R ^ 2 * κ)) (x : Pt) (ν σ : Fin 4) :
    ∑ α, pd (fun z => S23 κ (gNach R) α ν σ z) α x = -U16 κ lam ρ₀ (gNach R) uRest ν σ x := by
  have e : ∀ α, pd (fun z => S23 κ (gNach R) α ν σ z) α x = pd (Snach κ R α ν σ) α x := fun α => by
    arith_congr; funext z; exact S23_nach hR hκ.ne' z α ν σ
  simp only [e]
  have e2 : ∀ α, pd (Snach κ R α ν σ) α x = 1 / (4 * R ^ 2 * κ) * ((dl α ν - dl α 3 * dl ν 3)
      * pd (fun z => xs z σ / wN R z ^ 2) α x + (dl α σ + 2 * (dl α 3 * dl σ 3))
      * pd (fun z => xs z ν / wN R z ^ 2) α x - 2 * (dl ν σ + dl ν 3 * dl σ 3)
      * pd (fun z => xs z α / wN R z ^ 2) α x - 3 * (dl α 3 * dl ν 3) * pd (fun z => xs z σ / wN R z ^ 4) α x) :=
    fun α => pd_comb _ _ _ _ _ R x σ ν α α
  simp only [e2, pd_xw, U16_nach hR.ne' hκ.ne']
  obtain ⟨hlam, hρ⟩ := rel_lam hR hκ hl hr
  subst hlam hρ
  have hw := (wN_pos R x).ne'
  have hR' := hR.ne'
  have hκ' := hκ.ne'
  fin_cases ν <;> fin_cases σ <;>
    simp [Fin.sum_univ_four, dl, ee, xs, NN, qN, wN] <;>
    field_simp <;> ring1

/-! ## (23) -/

theorem eq23 : Eq23 := by
  intro κ lam ρ₀ R hR hκ hl hr
  exact ⟨fun x h0 h0' h1 h1' ν σ => divS_pol hR hκ hl hr (show x ∈ boxP from ⟨h0, h0', h1, h1'⟩) ν σ,
    fun x ν σ => divS_nach hR hκ hl hr x ν σ⟩

/-! ## Where J₄ sits in the chart (7) -/

theorem F1pol_eq (κ R : ℝ) : F1pol κ R = Spol κ R 0 3 3 := by
  funext z; simp [F1pol, Spol, triF, biF, cP, pP, kP, uB, vB, wB]; ring

theorem F2pol_eq (κ R : ℝ) : F2pol κ R = Spol κ R 1 3 3 := by
  funext z; simp [F2pol, Spol, triF, biF, cP, pP, kP, uB, vB, wB]; ring

theorem eqFlux23 : EqFlux23 := by
  intro κ lam ρ₀ R hR hκ hl hr
  have hR' := hR.ne'
  have hκ' := hκ.ne'
  refine ⟨fun x h0 h0' h1 h1' => ?_, by unfold F1pol; fun_prop, by unfold F2pol; fun_prop, ?_, fun t => ?_⟩
  · have hx : x ∈ boxP := ⟨h0, h0', h1, h1'⟩
    have hs1 := (boxP_sin hx).2.ne'
    refine ⟨by rw [S23_pol hR hx, F1pol_eq], by rw [S23_pol hR hx, F2pol_eq], ?_, ?_, ?_⟩
    · rw [S23_pol hR hx]; simp [Spol, triF, biF, cP, pP, kP, uB, vB, wB]
    · rw [S23_pol hR hx]; simp [Spol, triF, biF, cP, pP, kP, uB, vB, wB]
    · rw [F1pol_eq, F2pol_eq, pd_Spol κ R hs1, pd_Spol κ R hs1, U16_pol hR hκ' hx]
      obtain ⟨hlam, hρ⟩ := rel_lam hR hκ hl hr
      subst hlam hρ
      simp [triF, triFd, biF, biFd, cP, pP, kP, uB, vB, wB, Upol, arr17, arr18, arr20, sgPol]
      field_simp
      simp only [Real.cos_sq']
      ring1
  · rintro x (h | h) <;> simp [F1pol, h]
  · refine ⟨?_, ((eq21 κ lam ρ₀ R t hR hκ).2.2 hl hr).1⟩
    rw [((eq21 κ lam ρ₀ R t hR hκ).2.2 hl hr).1]
    have hface : ∀ a c : ℝ, F2pol κ R ![a, Real.pi, c, t] - F2pol κ R ![a, 0, c, t] = -(2 * R / κ) := by
      intro a c
      simp only [F2pol, Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_pi, Real.cos_zero]
      ring
    simp only [hface, intervalIntegral.integral_const, smul_eq_mul]
    obtain ⟨-, hρ⟩ := rel_lam hR hκ hl hr
    rw [hρ]
    field_simp
    ring

end PartD

end Einstein1918.Energiesatz
