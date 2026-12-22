import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Energiesatz1918.Statements54
import EinsteinFormal.Energiesatz1918.Proofs53
import EinsteinFormal.Nov1915.Proofs8

/-!
# Proofs for *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), (24), (25) and the empty B, leg 54

The seven Props of `Statements54.lean`. Each part keeps its own opens.

* (24), its control and (25) (Part A): differentiation under the integral on the box with the bound of |∂₄𝔉₄| on a
  compact tube box × [l, r] ⊆ V, the slice derivatives, Mathlib's divergence theorem on the box with the outward normal
  and (23) integrated (`eq24`); the printed row against (23) for 𝔉 = (0, 0, x₃, 0), 𝔘⁴₄ = −1 on the unit cube, left 0,
  right 1 (`eq24pr`); a bounded function with constant derivative c has c = 0, and not without the bound (`eq24b`);
  (25): (24) on every cube with V = ℝ⁴, the uniform limit of the derivatives M − J₀ (`hasDerivAt_of_tendstoUniformly`),
  `eq24b`, and the integral over ℝ³ as the limit over the exhausting cubes (`tendsto_setIntegral_of_monotone`) (`eq25`).
* The surface value −M (Parts B2 and B1): the six faces of the cube as 6 ∫∫ f(√(L² + u² + v²)) L du dv for a radial
  field f(r) x_i (`cube_radial_faces`), the scaling to [−1, 1]² (`cube_square_scale`, `cube_flux_scaled`), ∫∫_{[−1,1]²}
  (1 + s² + t²)^{−3/2} = 2π/3 through the antiderivatives v/((1 + s²)√(1 + s² + v²)) and 2 arctan(s/√(2 + s²))
  (`cube_inner_deriv`, `cube_outer_deriv`, `cube_inner_integral`, `cube_outer_integral`, `cube_square_integral`), the
  root √((Lρ − α)/(Lρ + α)) → 1 and dominated convergence (`cube_root_limit`, `cube_square_tendsto`), so the face sum of
  (11a)'s 𝔉 → −M (`cube_flux_limit`); 𝔉 for every static diagonal field diag(u, u, u, v) with u < 0 < v, −√(−u³v) ∂_a
  u/(ϰu²) (`S23_static_isotropic`), hence f(r) x_a for (11a) where r > α and 0 for (22) with the Galilean spatial part
  (`pd_mass_radius`, `S23_mass_fields`), and the cube outside the ball r ≤ α for L > α (`pt3_castSucc`,
  `abs_spatial_le_rad3`, `eqSurf25`).
* The empty B, the identity (Part C): the pulled-back Galilean metric of the chart x₁ = ξ₁ + φ(ξ) entry by entry and as
  a matrix, √−g = 1 + ∂₁φ, its inverse in closed form, the bracket, the Christoffel symbols {μν, 1} = ∂_μ∂_νφ/(1 + ∂₁φ)
  and all others 0, the bracket P and ∂₄g = 0 (`gPull_shear_entry`, `gPull_shear_matrix`, `pd_gPull_shear_entry`,
  `br_shear`, `sqrtg_shear`, `inv_gPull_shear`, `chr23_shear`, `Pbr_shear`, `gfd_shear_time`, with the slice lemmas
  `pd_spat3_castSucc`, `pd_spat3_time`, `pd2_spat3_castSucc`, `pd2_spat3_time`, `pd2_spat3_time_right`), so 𝔘⁴₄ =
  dens451 at every point (`U16_shear`).
* The empty B, the integral and the distributions (Part D): ∫ ∂_i f = 0 over ℝ³ for f C¹ of compact support
  (`integral_pd3_eq_zero`), dens451 continuous, of compact support and a sum of such derivatives, so its integral is 0
  (`continuous_dens451`, `compact_dens451`, `integral_dens451_eq_zero`); the chart bijective, strictly increasing in ξ₁
  on each line, and the identity with g = etaG outside the support (`shear_line_bijective`, `bijective_shear`,
  `shear_outside`, `eqEmpty451`); a quadratic germ times a bump, scaled so that 1 + ∂₁φ > 0, gives any prescribed value
  at a point, and a second bump far away the opposite sign (`dens451_quadratic`, `dens451_congr_nhds`,
  `opposite_sign_dens451`, `exists_admissible_quadratic`, `eqEmpty451w`).

* Further lemmas (Part R): the last conjunct of (25) with J₄ named as leg 53 defines it, `Jsig U univ 3 t = M`
  (`eq25_J4`; `Eq25` does not name J₄).

`#print axioms` of each of the seven: `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option autoImplicit false

namespace Einstein1918.Energiesatz

/-! ## A: (24), its control and (25) -/

section PartA

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)

private lemma a24_continuous_pt3 :
    Continuous (fun p : (Fin 3 → ℝ) × ℝ => pt3 p.1 p.2) := by
  unfold pt3
  fun_prop

private lemma a24_continuous_slice (t : ℝ) :
    Continuous (fun ξ : Fin 3 → ℝ => pt3 ξ t) := by
  unfold pt3
  fun_prop

private lemma a24_continuousOn_pd {f : Pt → ℝ} {V : Set Pt}
    (hf : ContDiffOn ℝ 1 f V) (hV : IsOpen V) (i : Fin 4) :
    ContinuousOn (pd f i) V :=
  (hf.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const

private lemma a24_hasDerivAt_box (f : Pt → ℝ) (V : Set Pt)
    (a b : Fin 3 → ℝ) (t : ℝ) (hV : IsOpen V)
    (hbox : ∀ ξ ∈ Set.Icc a b, pt3 ξ t ∈ V) (hf : ContDiffOn ℝ 1 f V) :
    HasDerivAt (fun s => ∫ ξ in Set.Icc a b, f (pt3 ξ s))
      (∫ ξ in Set.Icc a b, pd f 3 (pt3 ξ t)) t := by
  have htube : ∀ᶠ s in 𝓝 t, ∀ ξ ∈ Set.Icc a b, pt3 ξ s ∈ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun ξ hξ => ?_
    have hc : Continuous (fun p : ℝ × (Fin 3 → ℝ) => pt3 p.2 p.1) := by
      unfold pt3
      fun_prop
    exact hc.continuousAt.eventually (hV.mem_nhds (hbox ξ hξ))
  obtain ⟨l, r, ht, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds htube
  have hin (ξ : Fin 3 → ℝ) (hξ : ξ ∈ Set.Icc a b) (s : ℝ) (hs : s ∈ Set.Icc l r) :
      pt3 ξ s ∈ V := hsub hs ξ hξ
  have hcf (s : ℝ) (hs : s ∈ Set.Icc l r) :
      ContinuousOn (fun ξ => f (pt3 ξ s)) (Set.Icc a b) :=
    hf.continuousOn.comp (a24_continuous_slice s).continuousOn (fun ξ hξ => hin ξ hξ s hs)
  have hcd (s : ℝ) (hs : s ∈ Set.Icc l r) :
      ContinuousOn (fun ξ => pd f 3 (pt3 ξ s)) (Set.Icc a b) :=
    (a24_continuousOn_pd hf hV 3).comp (a24_continuous_slice s).continuousOn
      (fun ξ hξ => hin ξ hξ s hs)
  have hcprod : ContinuousOn (fun p : (Fin 3 → ℝ) × ℝ => pd f 3 (pt3 p.1 p.2))
      (Set.Icc a b ×ˢ Set.Icc l r) :=
    (a24_continuousOn_pd hf hV 3).comp a24_continuous_pt3.continuousOn
      (fun p hp => hin p.1 hp.1 p.2 hp.2)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcprod
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Icc a b)) (F := fun s ξ => f (pt3 ξ s))
    (F' := fun s ξ => pd f 3 (pt3 ξ s)) (bound := fun _ => C) hI
    (Filter.eventually_of_mem hI fun s hs => (hcf s hs).aestronglyMeasurable measurableSet_Icc)
    (hcf t ht).integrableOn_Icc ((hcd t ht).aestronglyMeasurable measurableSet_Icc)
    ?_ (integrableOn_const (s := Set.Icc a b) (isCompact_Icc.measure_lt_top.ne)) ?_).2
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun ξ hξ s hs =>
      hC (ξ, s) ⟨hξ, hs⟩)
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun ξ hξ s hs =>
      hasDerivAt_comp_pt3_time ((hf.contDiffAt (hV.mem_nhds (hin ξ hξ s hs))).differentiableAt
        one_ne_zero))

private lemma a24_fderiv_slice {f : Pt → ℝ} {ξ : Fin 3 → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (pt3 ξ t)) (i : Fin 3) :
    fderiv ℝ (fun η => f (pt3 η t)) ξ (Pi.single i 1) = pd f (Fin.castSucc i) (pt3 ξ t) := by
  have hs : DifferentiableAt ℝ (fun η => pt3 η t) ξ := by
    refine differentiableAt_pi.2 fun j => ?_
    fin_cases j <;> dsimp [pt3] <;> fun_prop
  have hc : DifferentiableAt ℝ (fun η => f (pt3 η t)) ξ := hf.comp ξ hs
  rw [← hc.lineDeriv_eq_fderiv, (hasLineDerivAt_comp_pt3 i hf).lineDeriv]

/-- (24) on a box at a time. -/
theorem eq24 : Eq24 := by
  intro F u V a b t hV hab hbox hF hlaw
  refine ⟨a24_hasDerivAt_box (F 3) V a b t hV hbox (hF 3), ?_⟩
  have hd (α : Fin 4) (ξ : Fin 3 → ℝ) (hξ : ξ ∈ Set.Icc a b) :
      DifferentiableAt ℝ (F α) (pt3 ξ t) :=
    ((hF α).contDiffAt (hV.mem_nhds (hbox ξ hξ))).differentiableAt one_ne_zero
  have hcpd (α : Fin 4) : ContinuousOn (fun ξ => pd (F α) α (pt3 ξ t)) (Set.Icc a b) :=
    (a24_continuousOn_pd (hF α) hV α).comp (a24_continuous_slice t).continuousOn hbox
  have hi (α : Fin 4) : IntegrableOn (fun ξ => pd (F α) α (pt3 ξ t)) (Set.Icc a b) :=
    (hcpd α).integrableOn_Icc
  have hdf (i : Fin 3) (ξ : Fin 3 → ℝ) (hξ : ξ ∈ Set.Icc a b) :
      DifferentiableAt ℝ (fun η => F (Fin.castSucc i) (pt3 η t)) ξ := by
    apply (hd (Fin.castSucc i) ξ hξ).comp ξ
    refine differentiableAt_pi.2 fun j => ?_
    fin_cases j <;> dsimp [pt3] <;> fun_prop
  have he (ξ : Fin 3 → ℝ) (hξ : ξ ∈ Set.Icc a b) (i : Fin 3) :=
    a24_fderiv_slice (hd (Fin.castSucc i) ξ hξ) i
  have hscont : ContinuousOn (fun ξ => ∑ i : Fin 3,
      pd (F (Fin.castSucc i)) (Fin.castSucc i) (pt3 ξ t)) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun i _ => hcpd (Fin.castSucc i)
  have hdiv : (∫ ξ in Set.Icc a b, ∑ i : Fin 3,
      pd (F (Fin.castSucc i)) (Fin.castSucc i) (pt3 ξ t)) =
      faceSum24 (fun i ξ => F (Fin.castSucc i) (pt3 ξ t)) a b := by
    have hmain := integral_divergence_of_hasFDerivAt_off_countable' a b hab
      (fun i ξ => F (Fin.castSucc i) (pt3 ξ t))
      (fun i ξ => fderiv ℝ (fun η => F (Fin.castSucc i) (pt3 η t)) ξ)
      ∅ Set.countable_empty
      (fun i => (hF (Fin.castSucc i)).continuousOn.comp
        (a24_continuous_slice t).continuousOn hbox) ?_ ?_
    · change _ = faceSum24 (fun i ξ => F (Fin.castSucc i) (pt3 ξ t)) a b at hmain
      rw [← hmain]
      exact setIntegral_congr_fun measurableSet_Icc fun ξ hξ =>
        Finset.sum_congr rfl fun i _ => (he ξ hξ i).symm
    · intro ξ hξ i
      have hx : ξ ∈ Set.Icc a b := ⟨fun j => (hξ.1 j (Set.mem_univ _)).1.le,
        fun j => (hξ.1 j (Set.mem_univ _)).2.le⟩
      exact (hdf i ξ hx).hasFDerivAt
    · refine hscont.integrableOn_Icc.congr_fun (fun ξ hξ => ?_) measurableSet_Icc
      exact Finset.sum_congr rfl fun i _ => (he ξ hξ i).symm
  rw [← hdiv, ← integral_add hscont.integrableOn_Icc (hi 3)]
  calc
    _ = ∫ ξ in Set.Icc a b, -u (pt3 ξ t) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro ξ hξ
      simpa only [sum_four_split] using hlaw (pt3 ξ t) (hbox ξ hξ)
    _ = _ := integral_neg _

/-- The printed row of (24) is not the integral of (23) (a control). -/
theorem eq24pr : Eq24pr := by
  refine ⟨![fun _ => 0, fun _ => 0, fun x => x 2, fun _ => 0], fun _ => -1, ?_, ?_, ?_⟩
  · intro α
    fin_cases α
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2
    · exact contDiff_const
  · intro x
    norm_num [Fin.sum_univ_four, Einstein1915.Nov4.pd_const, Einstein1915.Nov18.pd_coord]
  · have hins (c : ℝ) (x : Fin 2 → ℝ) :
        Fin.insertNth (α := fun _ => ℝ) (1 : Fin 3) c x 2 = x 1 :=
      Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 3) c x (1 : Fin 2)
    norm_num [faceSum24pr, faceInt, pt3, Einstein1915.Nov4.pd_const,
      MeasureTheory.integral_const, Measure.real, Real.volume_Icc_pi, hins]

/-- Bounded with a constant derivative ⟹ derivative 0; boundedness needed. -/
theorem eq24b : Eq24b := by
  constructor
  · intro Φ c hd ⟨B, hB⟩
    have hz (s : ℝ) := (hd s).sub (hasDerivAt_const_mul (x := s) c)
    have ha (s : ℝ) : Φ s = Φ 0 + c * s := by
      have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
        (fun s => by simpa only [sub_self] using (hz s).deriv) s 0
      change Φ s - c * s = Φ 0 - c * 0 at h
      simp only [mul_zero, sub_zero] at h
      linarith only [h]
    by_contra hc
    have hm : c * ((B + |Φ 0| + 1) / c) = B + |Φ 0| + 1 := by field_simp
    have hb := (abs_le.mp (hB ((B + |Φ 0| + 1) / c))).2
    rw [ha, hm] at hb
    linarith only [hb, neg_abs_le (Φ 0)]
  · intro h
    have h1 := h (fun s => s) 1 hasDerivAt_id
    norm_num at h1

/-- (25). -/
theorem eq25 : Eq25 := by
  intro F u M J₀ Φ hF hlaw hflux hu hΦ hbounded
  have hlim : TendstoUniformly
      (fun L t => -faceSum24 (fun i ξ => F (Fin.castSucc i) (pt3 ξ t))
        (fun _ => -L) (fun _ => L) - ∫ ξ in cube3 L, u (pt3 ξ t))
      (fun _ => M - J₀) atTop := by
    convert hflux.neg.sub hu using 1
    funext s
    exact (sub_left_inj).2 (neg_neg M).symm
  have hderiv (t : ℝ) : HasDerivAt Φ (M - J₀) t := by
    refine hasDerivAt_of_tendstoUniformly hlim ?_ hΦ t
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL s
    have hab : (fun _ : Fin 3 => -L) ≤ (fun _ => L) := fun _ => by linarith only [hL]
    obtain ⟨hd, hb⟩ := eq24 F u Set.univ (fun _ => -L) (fun _ => L) s
      isOpen_univ hab (fun _ _ => Set.mem_univ _) (fun α => (hF α).contDiffOn)
      (fun x _ => hlaw x)
    have he : (∫ ξ in Set.Icc (fun _ : Fin 3 => -L) (fun _ => L), pd (F 3) 3 (pt3 ξ s)) =
        -faceSum24 (fun i ξ => F (Fin.castSucc i) (pt3 ξ s)) (fun _ => -L) (fun _ => L) -
          ∫ ξ in cube3 L, u (pt3 ξ s) := by
      change _ = -_ - ∫ ξ in Set.Icc (fun _ : Fin 3 => -L) (fun _ => L), u (pt3 ξ s)
      linarith only [hb]
    rw [he] at hd
    exact hd
  have hzero : M - J₀ = 0 := eq24b.1 Φ (M - J₀) hderiv hbounded
  have hJM : J₀ = M := by linarith only [hzero]
  refine ⟨hJM, ?_, ?_⟩
  · exact is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
      (fun t => (hderiv t).deriv.trans hzero)
  · intro hi t
    have hexhaust : (⋃ L : ℝ, cube3 L) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ξ
      refine Set.mem_iUnion.mpr ⟨‖ξ‖, ?_⟩
      constructor
      · intro i
        exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm ξ i)).1
      · intro i
        exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm ξ i)).2
    have hmono : Monotone cube3 := by
      intro L K hLK
      exact Set.Icc_subset_Icc (fun _ => neg_le_neg hLK) (fun _ => hLK)
    have hint : IntegrableOn (fun ξ => u (pt3 ξ t)) (⋃ L : ℝ, cube3 L) := by
      rw [hexhaust, integrableOn_univ]
      exact hi t
    have hfull := tendsto_setIntegral_of_monotone (s := cube3)
      (fun L : ℝ => measurableSet_Icc) hmono hint
    rw [hexhaust, setIntegral_univ] at hfull
    exact (tendsto_nhds_unique hfull (hu.tendsto_at t)).trans hJM

end PartA

/-! ## B2: the cube limit -/

section PartB2

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open scoped Pointwise

private lemma cube_radial_faces (f : ℝ → ℝ) (L : ℝ) :
    faceSum24 (fun i ξ => f (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)) * ξ i)
      (fun _ => -L) (fun _ => L) =
      6 * ∫ x in Set.Icc (fun _ : Fin 2 => -L) (fun _ => L),
        f (Real.sqrt (L ^ 2 + x 0 ^ 2 + x 1 ^ 2)) * L := by
  have hsq (i : Fin 3) (c : ℝ) (x : Fin 2 → ℝ) :
      (i.insertNth c x : Fin 3 → ℝ) 0 ^ 2 + (i.insertNth c x : Fin 3 → ℝ) 1 ^ 2 +
        (i.insertNth c x : Fin 3 → ℝ) 2 ^ 2 = c ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    fin_cases i <;> norm_num [Fin.insertNth, Fin.succAboveCases] <;> ring
  have hf (i : Fin 3) (c : ℝ) :
      faceInt (fun ξ => f (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)) * ξ i)
        (fun _ => -L) (fun _ => L) i c =
        ∫ x in Set.Icc (fun _ : Fin 2 => -L) (fun _ => L),
          f (Real.sqrt (c ^ 2 + x 0 ^ 2 + x 1 ^ 2)) * c := by
    unfold faceInt
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [hsq, Fin.insertNth_apply_same]
  simp only [faceSum24, hf, neg_sq, mul_neg, integral_neg, sub_neg_eq_add,
    Fin.sum_univ_three]
  ring

private lemma cube_square_scale (f : (Fin 2 → ℝ) → ℝ) {L : ℝ} (hL : 0 < L) :
    (∫ x in Set.Icc (fun _ : Fin 2 => -L) (fun _ => L), f x) =
      L ^ 2 * ∫ x in Set.Icc (fun _ : Fin 2 => -1) (fun _ => 1), f (L • x) := by
  have hs : L • Set.Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1) =
      Set.Icc (fun _ : Fin 2 => -L) (fun _ => L) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      constructor <;> intro i
      · change -L ≤ L * x i
        nlinarith [hx.1 i]
      · change L * x i ≤ L
        nlinarith [hx.2 i]
    · intro hy
      refine ⟨fun i => y i / L, ⟨?_, ?_⟩, ?_⟩
      · intro i
        exact (le_div_iff₀ hL).2 (by simpa only [neg_one_mul] using hy.1 i)
      · intro i
        exact (div_le_iff₀ hL).2 (by simpa only [one_mul] using hy.2 i)
      · ext i
        change L * (y i / L) = y i
        field_simp
  have h := Measure.setIntegral_comp_smul_of_pos volume f
    (Set.Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1)) hL
  rw [hs] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul] at h
  rw [h]
  field_simp

private lemma cube_inner_deriv (s w : ℝ) :
    HasDerivAt (fun v : ℝ => v / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2 + v ^ 2)))
      (1 / Real.sqrt (1 + s ^ 2 + w ^ 2) ^ 3) w := by
  have ha : 0 < 1 + s ^ 2 := by positivity
  have hq : 0 < 1 + s ^ 2 + w ^ 2 := by positivity
  have hr : 0 < Real.sqrt (1 + s ^ 2 + w ^ 2) := Real.sqrt_pos.2 hq
  have hd : HasDerivAt (fun v : ℝ => 1 + s ^ 2 + v ^ 2) (2 * w) w := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, zero_add] using
      (hasDerivAt_const w (1 + s ^ 2)).fun_add ((hasDerivAt_id' w).fun_pow 2)
  convert (hasDerivAt_id' w).fun_div ((hd.sqrt hq.ne').const_mul (1 + s ^ 2))
    (mul_ne_zero ha.ne' hr.ne') using 1
  field_simp [ha.ne', hr.ne']
  nlinarith [Real.sq_sqrt hq.le]

private lemma cube_outer_deriv (s : ℝ) :
    HasDerivAt (fun v : ℝ => 2 * Real.arctan (v / Real.sqrt (2 + v ^ 2)))
      (2 / ((1 + s ^ 2) * Real.sqrt (2 + s ^ 2))) s := by
  have hq : 0 < 2 + s ^ 2 := by positivity
  have hr : 0 < Real.sqrt (2 + s ^ 2) := Real.sqrt_pos.2 hq
  have hd : HasDerivAt (fun v : ℝ => 2 + v ^ 2) (2 * s) s := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, zero_add] using
      (hasDerivAt_const s 2).fun_add ((hasDerivAt_id' s).fun_pow 2)
  convert (((hasDerivAt_id' s).fun_div (hd.sqrt hq.ne') hr.ne').arctan).const_mul 2 using 1
  field_simp [hr.ne']
  nlinarith [Real.sq_sqrt hq.le]

private lemma cube_inner_integral (s : ℝ) :
    (∫ w in (-1 : ℝ)..1, 1 / Real.sqrt (1 + s ^ 2 + w ^ 2) ^ 3) =
      2 / ((1 + s ^ 2) * Real.sqrt (2 + s ^ 2)) := by
  have hc : Continuous (fun w : ℝ => 1 / Real.sqrt (1 + s ^ 2 + w ^ 2) ^ 3) := by
    have h0 : ∀ w : ℝ, Real.sqrt (1 + s ^ 2 + w ^ 2) ^ 3 ≠ 0 := fun w => by positivity
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ => cube_inner_deriv s w) (hc.intervalIntegrable (-1) 1)]
  norm_num only [one_pow, neg_one_sq]
  rw [show 1 + s ^ 2 + 1 = 2 + s ^ 2 by ring]
  ring

private lemma cube_outer_integral :
    (∫ s in (-1 : ℝ)..1, 2 / ((1 + s ^ 2) * Real.sqrt (2 + s ^ 2))) =
      2 * Real.pi / 3 := by
  have hc : Continuous (fun s : ℝ => 2 / ((1 + s ^ 2) * Real.sqrt (2 + s ^ 2))) := by
    have h0 : ∀ s : ℝ, (1 + s ^ 2) * Real.sqrt (2 + s ^ 2) ≠ 0 := fun s => by positivity
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => cube_outer_deriv s) (hc.intervalIntegrable (-1) 1)]
  simp only [one_pow, neg_one_sq, show (2 : ℝ) + 1 = 3 by norm_num,
    neg_div, one_div, Real.arctan_neg, Real.arctan_inv_sqrt_three]
  ring

private lemma cube_square_integral :
    (∫ x in Set.Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1),
      1 / Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) ^ 3) = 2 * Real.pi / 3 := by
  have hs : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹'
      Set.Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1) =
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext x
    change ((fun _ : Fin 2 => (-1 : ℝ)) ≤ ![x.1, x.2] ∧
      ![x.1, x.2] ≤ (fun _ : Fin 2 => (1 : ℝ))) ↔
      ((-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ (-1 ≤ x.2 ∧ x.2 ≤ 1))
    simp only [Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  have he := (volume_preserving_finTwoArrow ℝ).symm.setIntegral_preimage_emb
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
    (fun x : Fin 2 → ℝ => 1 / Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) ^ 3)
    (Set.Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1))
  rw [hs] at he
  have hc : Continuous (fun p : ℝ × ℝ => 1 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3) := by
    have h0 : ∀ p : ℝ × ℝ, Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3 ≠ 0 := fun p => by positivity
    fun_prop (disch := assumption)
  calc
    _ = ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        1 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3 := he.symm
    _ = ∫ s in Set.Icc (-1 : ℝ) 1, ∫ w in Set.Icc (-1 : ℝ) 1,
        1 / Real.sqrt (1 + s ^ 2 + w ^ 2) ^ 3 :=
      setIntegral_prod (μ := volume) (ν := volume) _ (by
        simpa only [Set.Icc_prod_eq, Measure.volume_eq_prod] using
          (hc.continuousOn.integrableOn_Icc (μ := volume) (a := ((-1 : ℝ), (-1 : ℝ)))
            (b := ((1 : ℝ), (1 : ℝ)))))
    _ = ∫ s in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
        1 / Real.sqrt (1 + s ^ 2 + w ^ 2) ^ 3 := by
      simp_rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    _ = ∫ s in (-1 : ℝ)..1, 2 / ((1 + s ^ 2) * Real.sqrt (2 + s ^ 2)) :=
      intervalIntegral.integral_congr (fun s _ => cube_inner_integral s)
    _ = 2 * Real.pi / 3 := cube_outer_integral

private lemma cube_flux_scaled (κ α : ℝ) (hκ : κ ≠ 0) {L : ℝ} (hL : 0 < L) :
    faceSum24 (fun i ξ => f11a κ α (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)) * ξ i)
      (fun _ => -L) (fun _ => L) =
      (-6 * (α / κ)) * ∫ x in Set.Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1),
        (1 / Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) ^ 3) *
          Real.sqrt ((L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) - α) /
            (L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) + α)) := by
  rw [cube_radial_faces, cube_square_scale _ hL]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hs : Real.sqrt (L ^ 2 + (L • x) 0 ^ 2 + (L • x) 1 ^ 2) =
      L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show L ^ 2 + (L * x 0) ^ 2 + (L * x 1) ^ 2 =
      L ^ 2 * (1 + x 0 ^ 2 + x 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs, abs_of_pos hL]
  dsimp only
  rw [hs, f11a]
  field_simp

private lemma cube_root_limit (α ρ : ℝ) (hρ : 0 < ρ) :
    Tendsto (fun L : ℝ => Real.sqrt ((L * ρ - α) / (L * ρ + α))) atTop (𝓝 1) := by
  have hg : Tendsto (fun L : ℝ => L * ρ + α) atTop atTop :=
    tendsto_atTop_add_const_right atTop α (tendsto_id.atTop_mul_const hρ)
  have hz := hg.const_div_atTop (2 * α)
  have hr : Tendsto (fun L : ℝ => 1 - 2 * α / (L * ρ + α)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hz
  refine (show Tendsto (fun L : ℝ => Real.sqrt (1 - 2 * α / (L * ρ + α)))
    atTop (𝓝 1) by simpa only [Real.sqrt_one] using hr.sqrt).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop (0 : ℝ))] with L hL
  arith_congr
  field_simp [hL.ne']
  ring

private lemma cube_square_tendsto (α : ℝ) (hα : 0 < α) :
    Tendsto (fun L : ℝ =>
      ∫ x in Set.Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1),
        (1 / Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) ^ 3) *
          Real.sqrt ((L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) - α) /
            (L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) + α))) atTop
      (𝓝 (∫ x in Set.Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1),
        1 / Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) ^ 3)) := by
  have hρ (x : Fin 2 → ℝ) : 1 ≤ Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) := by
    apply Real.one_le_sqrt.2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hc : Continuous (fun x : Fin 2 → ℝ =>
        (1 / Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) ^ 3) *
          Real.sqrt ((L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) - α) /
            (L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) + α))) := by
      have h0 : ∀ x : Fin 2 → ℝ, Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) ^ 3 ≠ 0 := fun x => by positivity
      have h1 : ∀ x : Fin 2 → ℝ, L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) + α ≠ 0 := fun x => by positivity
      fun_prop (disch := assumption)
    exact hc.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    apply Filter.Eventually.of_forall
    intro x
    have hp : 0 < Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) := lt_of_lt_of_le zero_lt_one (hρ x)
    have hb : 1 / Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) ^ 3 ≤ 1 := by
      apply (div_le_one (pow_pos hp 3)).2
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (hρ x) 3
    have hd : 0 < L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) + α := by positivity
    have hr : Real.sqrt ((L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) - α) /
        (L * Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) + α)) ≤ 1 := by
      apply Real.sqrt_le_one.2
      apply (div_le_one hd).2
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hb hr (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · exact (continuous_const : Continuous (fun _ : Fin 2 → ℝ => (1 : ℝ))).continuousOn.integrableOn_Icc
      (μ := volume)
  · apply Filter.Eventually.of_forall
    intro x
    simpa only [mul_one] using tendsto_const_nhds.mul
      (cube_root_limit α (Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2))
        (lt_of_lt_of_le zero_lt_one (hρ x)))

/-- The surface integral of (24) over the cube [−L, L]³ for the field 𝔉_i = f(r) x_i of (11a) tends to −M. -/
theorem cube_flux_limit (κ M α : ℝ) (hκ : 0 < κ) (hM : 0 < M) (hα : α = κ * M / (4 * Real.pi)) :
    Tendsto (fun L => faceSum24 (fun i ξ => f11a κ α (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)) * ξ i)
      (fun _ => -L) (fun _ => L)) atTop (𝓝 (-M)) := by
  have hαpos : 0 < α := by
    rw [hα]
    exact div_pos (mul_pos hκ hM) (mul_pos (by norm_num) Real.pi_pos)
  have ht := (cube_square_tendsto α hαpos).const_mul (-6 * (α / κ))
  rw [cube_square_integral] at ht
  have hm : -6 * (α / κ) * (2 * Real.pi / 3) = -M := by
    rw [hα]
    field_simp
    ring
  rw [hm] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (cube_flux_scaled κ α hκ.ne' hL).symm

end PartB2

/-! ## B1: the surface value −M -/

section PartB1

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov4 (pd_const pd_add pd_sub pd_neg)
open Einstein1915.Nov18 (rr xs contDiffAt_rr pd_rr pd_div_fun)
open Einstein1916.Grundlage (gup sqrtg chr23)

private theorem pd_mass_radius (α : ℝ) {x : Pt} (hx : rad3 x ≠ 0) (c : Fin 4) :
    pd (fun y => α / rad3 y) c x = -α * xs x c / rad3 x ^ 3 := by
  change pd (fun y => α / rr y) c x = -α * xs x c / rr x ^ 3
  have hr : DifferentiableAt ℝ rr x :=
    (contDiffAt_rr hx).differentiableAt (by norm_num)
  rw [pd_div_fun (by fun_prop) hr hx, pd_const, pd_rr hx]
  field_simp
  ring

set_option maxHeartbeats 800000 in
private theorem S23_static_isotropic (κ : ℝ) (hκ : κ ≠ 0) (u v : Pt → ℝ)
    (U : Set Pt) (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    (hsgn : ∀ z ∈ U, u z < 0 ∧ 0 < v z) {x : Pt} (hx : x ∈ U)
    (htu : pd u 3 x = 0) (htv : pd v 3 x = 0) (a : Fin 4) :
    S23 κ (fun z => Matrix.diagonal ![u z, u z, u z, v z]) a 3 3 x =
      -Real.sqrt (-(u x * u x * u x * v x)) * pd u a x / (κ * u x ^ 2) := by
  let d : Pt → Fin 4 → ℝ := fun z => ![u z, u z, u z, v z]
  have hd : ∀ i, d x i ≠ 0 := by
    intro i
    fin_cases i <;> first
      | simpa [d] using (hsgn x hx).1.ne
      | simpa [d] using (hsgn x hx).2.ne'
  have hC : ∀ μ ν, ContDiffOn ℝ 1 (fun z => Matrix.diagonal (d z) μ ν) U := by
    intro μ ν
    by_cases h : μ = ν
    · subst ν
      simp only [Matrix.diagonal_apply_eq]
      fin_cases μ <;> first | simpa [d] using hu | simpa [d] using hv
    · simpa only [Matrix.diagonal_apply_ne _ h] using
        (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : Pt => (0 : ℝ)) U)
  have hn : ∀ z ∈ U, (Matrix.diagonal (d z)).det < 0 := by
    intro z hz
    obtain ⟨hu', hv'⟩ := hsgn z hz
    simp only [Matrix.det_diagonal, Fin.prod_univ_four, d, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hu' hu') hu') hv'
  have hF := (eqJet23_field κ 0 (fun z => Matrix.diagonal (d z)) U x hU hx hC
    (fun z _ μ ν => diag_symm _ μ ν) hn).2
  change S23 κ (fun z => Matrix.diagonal (d z)) a 3 3 x = _
  simp only [S23, hF, gup_diag hd, chr23_diag d hd, br_diag, sqrtg_diag]
  fin_cases a <;> simp [Fin.sum_univ_four, dl, d, htu, htv] <;>
    field_simp [hκ, (hsgn x hx).1.ne, (hsgn x hx).2.ne'] <;> ring

private theorem S23_mass_fields (κ α : ℝ) (hκ : κ ≠ 0) (hα : 0 < α)
    {x : Pt} (hx : α < rad3 x) :
    (∀ a, S23 κ (g11a α) a 3 3 x = f11a κ α (rad3 x) * xs x a) ∧
      ∀ a, S23 κ (g22f α) a 3 3 x = 0 := by
  let U : Set Pt := {z | α < rad3 z}
  have hU : IsOpen U := isOpen_lt continuous_const Einstein1915.Nov18.continuous_rr
  have hr : 0 < rad3 x := lt_trans hα hx
  have hq : ContDiffOn ℝ 1 (fun z => α / rad3 z) U := by
    intro z hz
    have hz0 : rad3 z ≠ 0 := (lt_trans hα hz).ne'
    have hrad : ContDiffAt ℝ 1 rad3 z := (contDiffAt_rr hz0).of_le (by norm_num)
    exact (contDiffAt_const.div hrad hz0).contDiffWithinAt
  have hdiff : DifferentiableAt ℝ (fun z => α / rad3 z) x :=
    (hq x hx).differentiableWithinAt (by norm_num) |>.differentiableAt (hU.mem_nhds hx)
  have hp (c : Fin 4) : pd (fun z => -(1 + α / rad3 z)) c x =
      α * xs x c / rad3 x ^ 3 := by
    rw [pd_neg, pd_add (by fun_prop) hdiff, pd_const, pd_mass_radius α hr.ne']
    ring
  have ht (c : Fin 4) : pd (fun z => 1 - α / rad3 z) c x =
      α * xs x c / rad3 x ^ 3 := by
    rw [pd_sub (by fun_prop) hdiff, pd_const, pd_mass_radius α hr.ne']
    ring
  have hp3 : pd (fun z => -(1 + α / rad3 z)) 3 x = 0 := by
    rw [hp]
    simp only [xs, ite_true, mul_zero, zero_div]
  have ht3 : pd (fun z => 1 - α / rad3 z) 3 x = 0 := by
    rw [ht]
    simp only [xs, ite_true, mul_zero, zero_div]
  have hsgn : ∀ z ∈ U, -(1 + α / rad3 z) < 0 ∧ 0 < 1 - α / rad3 z := by
    intro z hz
    have hzpos : 0 < rad3 z := lt_trans hα hz
    have hdiv : α / rad3 z < 1 := (div_lt_one hzpos).2 hz
    have hdivpos := div_pos hα hzpos
    constructor <;> linarith
  have hA : 0 < 1 + α / rad3 x := by positivity
  have hsum : rad3 x + α ≠ 0 := (add_pos hr hα).ne'
  have hsqrt :
      Real.sqrt (- (-(1 + α / rad3 x) * -(1 + α / rad3 x) *
        -(1 + α / rad3 x) * (1 - α / rad3 x))) =
      (1 + α / rad3 x) ^ 2 * Real.sqrt ((rad3 x - α) / (rad3 x + α)) := by
    have he : -( -(1 + α / rad3 x) * -(1 + α / rad3 x) *
        -(1 + α / rad3 x) * (1 - α / rad3 x)) =
        ((1 + α / rad3 x) ^ 2) ^ 2 * ((rad3 x - α) / (rad3 x + α)) := by
      field_simp [hr.ne', hsum]
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  constructor
  · intro a
    change S23 κ (fun z => Matrix.diagonal ![-(1 + α / rad3 z), -(1 + α / rad3 z),
      -(1 + α / rad3 z), 1 - α / rad3 z]) a 3 3 x = _
    rw [S23_static_isotropic κ hκ _ _ U hU (contDiffOn_const.add hq).neg
      (contDiffOn_const.sub hq) hsgn hx hp3 ht3, hp, hsqrt]
    simp only [f11a, neg_sq]
    field_simp [hκ, hr.ne', hA.ne']
  · intro a
    change S23 κ (fun z => Matrix.diagonal ![(-1 : ℝ), -1, -1, 1 - α / rad3 z]) a 3 3 x = _
    rw [S23_static_isotropic κ hκ _ _ U hU contDiffOn_const
      (contDiffOn_const.sub hq) (fun z hz => ⟨by norm_num, (hsgn z hz).2⟩)
      hx (pd_const _ _) ht3]
    simp only [pd_const, mul_zero, zero_div]

private theorem pt3_castSucc (ξ : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    pt3 ξ t (Fin.castSucc i) = ξ i := by
  fin_cases i <;> rfl

private theorem abs_spatial_le_rad3 (ξ : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    |ξ i| ≤ rad3 (pt3 ξ t) := by
  change |ξ i| ≤ rr (pt3 ξ t)
  have hi : Fin.castSucc i ≠ 3 := by fin_cases i <;> decide
  simpa only [xs, ite_eq_right hi, pt3_castSucc] using
    Einstein1915.Nov18.abs_xs_le_rr (pt3 ξ t) (Fin.castSucc i)

/-- § 5's surface value −M. -/
theorem eqSurf25 : EqSurf25 := by
  intro κ M α hκ hM hα
  have ha : 0 < α := by
    rw [hα]
    exact div_pos (mul_pos hκ hM) (mul_pos (by norm_num) Real.pi_pos)
  have hpoint (x : Pt) (hx : α < rad3 x) := S23_mass_fields κ α hκ.ne' ha hx
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_, (hpoint x hx).2⟩
    · intro i
      have hi : Fin.castSucc i ≠ 3 := by fin_cases i <;> decide
      simpa only [xs, ite_eq_right hi] using (hpoint x hx).1 (Fin.castSucc i)
    · simpa only [xs, ite_true, mul_zero] using (hpoint x hx).1 3
  · intro r hr
    have hr0 : r ≠ 0 := (lt_trans ha hr).ne'
    have hcoef : 4 * Real.pi * α / κ = M := by
      rw [hα]
      field_simp
    calc
      4 * Real.pi * r ^ 3 * f11a κ α r =
          -(4 * Real.pi * α / κ) * Real.sqrt ((r - α) / (r + α)) := by
        unfold f11a
        field_simp [hκ.ne', hr0]
      _ = _ := by rw [hcoef]
  · intro t
    apply (cube_flux_limit κ M α hκ hM hα).congr'
    filter_upwards [eventually_gt_atTop α] with L hL
    have hLpos : 0 < L := lt_trans ha hL
    have hface (i : Fin 3) (c : ℝ) (hc : |c| = L) :
        faceInt (fun ξ => S23 κ (g11a α) (Fin.castSucc i) 3 3 (pt3 ξ t))
            (fun _ => -L) (fun _ => L) i c =
          faceInt (fun ξ => f11a κ α (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)) * ξ i)
            (fun _ => -L) (fun _ => L) i c := by
      unfold faceInt
      apply setIntegral_congr_fun measurableSet_Icc
      intro y _
      have hrad : L ≤ rad3 (pt3 (i.insertNth c y) t) := by
        simpa only [Fin.insertNth_apply_same, hc] using
          abs_spatial_le_rad3 (i.insertNth c y) t i
      have hi : Fin.castSucc i ≠ 3 := by fin_cases i <;> decide
      change S23 κ (g11a α) (Fin.castSucc i) 3 3 (pt3 (i.insertNth c y) t) =
        f11a κ α (rad3 (pt3 (i.insertNth c y) t)) * (i.insertNth c y : Fin 3 → ℝ) i
      simpa only [xs, ite_eq_right hi, pt3_castSucc] using
        (hpoint (pt3 (i.insertNth c y) t) (lt_of_lt_of_le hL hrad)).1 (Fin.castSucc i)
    unfold faceSum24
    apply Finset.sum_congr rfl
    intro i _
    rw [hface i L (abs_of_pos hLpos), hface i (-L) (by rw [abs_neg, abs_of_pos hLpos])]

end PartB1

/-! ## C: the empty B, the identity -/

section PartC

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov4 (pd2 br pd_const pd_add pd_sub pd_neg pd_mul pd2_comm
  differentiableAt_pd)
open Einstein1915.Nov18 (pd_coord)
open Einstein1916.Grundlage (gup gup_apply sqrtg chr23)

private lemma contDiff_spat3 : ContDiff ℝ 3 spat3 := by
  unfold spat3
  fun_prop

private lemma pd_spat3_castSucc {f : (Fin 3 → ℝ) → ℝ} {y : Pt}
    (hf : DifferentiableAt ℝ f (spat3 y)) (i : Fin 3) :
    pd (fun z => f (spat3 z)) i.castSucc y = pd3 f i (spat3 y) := by
  let S : Pt →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.castSucc
  change fderiv ℝ (f ∘ S) y (Pi.single i.castSucc 1) = _
  have hc := fderiv_comp (f := S) (g := f) y hf S.differentiableAt
  rw [hc, ContinuousLinearMap.comp_apply]
  have hs : S (Pi.single i.castSucc 1) = Pi.single i 1 := by
    ext j
    simp [S, Pi.single_apply, Fin.castSucc_inj]
  rw [S.fderiv, hs]
  rfl

private lemma pd_spat3_time (f : (Fin 3 → ℝ) → ℝ) (y : Pt) :
    pd (fun z => f (spat3 z)) 3 y = 0 := by
  by_cases hf : DifferentiableAt ℝ (fun z => f (spat3 z)) y
  · have hline : HasDerivAt (fun s : ℝ => y + s • Pi.single 3 1)
        (Pi.single 3 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (3 : Fin 4) (1 : ℝ))).const_add y
    have hs : ∀ s : ℝ, spat3 (y + s • Pi.single 3 1) = spat3 y := by
      intro s
      ext i
      fin_cases i <;> simp [spat3]
    have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have he : (fun z => f (spat3 z)) ∘ (fun s : ℝ => y + s • Pi.single 3 1) =
        fun _ => f (spat3 y) := by
      funext s
      exact congrArg f (hs s)
    rw [he] at hd
    exact hd.unique (hasDerivAt_const 0 (f (spat3 y)))
  · simp only [pd, fderiv_zero_of_not_differentiableAt hf, _root_.zero_apply]

private lemma contDiff_pd3 {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ) (i : Fin 3) :
    ContDiff ℝ 2 (pd3 φ i) :=
  (hφ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

private lemma gPull_shear_entry {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (y : Pt) (μ ν : Fin 4) :
    gPull (shear φ) y μ ν =
      -(((if μ = 0 then 1 else 0) + pd (fun z => φ (spat3 z)) μ y) *
        ((if ν = 0 then 1 else 0) + pd (fun z => φ (spat3 z)) ν y))
      - (if μ = 1 ∧ ν = 1 then 1 else 0)
      - (if μ = 2 ∧ ν = 2 then 1 else 0)
      + (if μ = 3 ∧ ν = 3 then 1 else 0) := by
  have hd : DifferentiableAt ℝ (fun z => φ (spat3 z)) y :=
    (hφ.comp contDiff_spat3).differentiable (by norm_num) y
  have hsum (c : Fin 4) := pd_add (hasFDerivAt_apply 0 y).differentiableAt hd c
  fin_cases μ <;> fin_cases ν <;>
    simp [gPull, Fin.sum_univ_four, shear, hsum, pd_coord, etaG] <;> ring

private lemma gPull_shear_matrix {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ) (y : Pt) :
    gPull (shear φ) y =
      let a := 1 + pd3 φ 0 (spat3 y)
      let b := pd3 φ 1 (spat3 y)
      let c := pd3 φ 2 (spat3 y)
      !![-a ^ 2, -a * b, -a * c, 0;
         -a * b, -(1 + b ^ 2), -b * c, 0;
         -a * c, -b * c, -(1 + c ^ 2), 0;
         0, 0, 0, 1] := by
  have hd := hφ.differentiable (by norm_num)
  have h0 := pd_spat3_castSucc (hd (spat3 y)) 0
  have h1 := pd_spat3_castSucc (hd (spat3 y)) 1
  have h2 := pd_spat3_castSucc (hd (spat3 y)) 2
  change pd (fun z => φ (spat3 z)) 0 y = _ at h0
  change pd (fun z => φ (spat3 z)) 1 y = _ at h1
  change pd (fun z => φ (spat3 z)) 2 y = _ at h2
  ext μ ν
  rw [gPull_shear_entry hφ]
  fin_cases μ <;> fin_cases ν <;>
    simp [h0, h1, h2, pd_spat3_time] <;> ring

private lemma pd_gPull_shear_entry {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (y : Pt) (μ ν c : Fin 4) :
    pd (fun z => gPull (shear φ) z μ ν) c y =
      -(((if μ = 0 then 1 else 0) + pd (fun z => φ (spat3 z)) μ y) *
          pd2 (fun z => φ (spat3 z)) ν c y +
        ((if ν = 0 then 1 else 0) + pd (fun z => φ (spat3 z)) ν y) *
          pd2 (fun z => φ (spat3 z)) μ c y) := by
  let f : Pt → ℝ := fun z => φ (spat3 z)
  let q : Fin 4 → Pt → ℝ := fun i z => (if i = 0 then 1 else 0) + pd f i z
  have hf : ContDiffAt ℝ 2 f y := ((hφ.comp contDiff_spat3).of_le (by norm_num)).contDiffAt
  have hd (i : Fin 4) : DifferentiableAt ℝ (pd f i) y := differentiableAt_pd hf i
  have hq (i : Fin 4) : DifferentiableAt ℝ (q i) y :=
    (differentiableAt_const _).add (hd i)
  have hp (i : Fin 4) : pd (q i) c y = pd2 f i c y := by
    dsimp [q]
    rw [pd_add (differentiableAt_const _) (hd i), pd_const, zero_add]
    rfl
  have he : (fun z => gPull (shear φ) z μ ν) = fun z =>
      -(q μ z * q ν z) +
        (-(if μ = 1 ∧ ν = 1 then 1 else 0) - (if μ = 2 ∧ ν = 2 then 1 else 0) +
          (if μ = 3 ∧ ν = 3 then 1 else 0)) := by
    funext z
    rw [gPull_shear_entry hφ]
    dsimp [q, f]
    ring
  have hneg : DifferentiableAt ℝ (fun z => -(q μ z * q ν z)) y := ((hq μ).mul (hq ν)).neg
  rw [he, pd_add hneg (differentiableAt_const _), pd_const,
    pd_neg, pd_mul (hq μ) (hq ν), hp, hp, add_zero]

private lemma br_shear {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (y : Pt) (μ ν α : Fin 4) :
    br (gPull (shear φ)) μ ν α y =
      -(((if α = 0 then 1 else 0) + pd (fun z => φ (spat3 z)) α y) *
        pd2 (fun z => φ (spat3 z)) μ ν y) := by
  have hf : ContDiffAt ℝ 2 (fun z => φ (spat3 z)) y :=
    ((hφ.comp contDiff_spat3).of_le (by norm_num)).contDiffAt
  simp only [br, pd_gPull_shear_entry hφ]
  rw [pd2_comm hf α ν, pd2_comm hf α μ, pd2_comm hf ν μ]
  ring

private lemma sqrtg_shear {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hpos : ∀ ξ, 0 < 1 + pd3 φ 0 ξ) (y : Pt) :
    sqrtg (gPull (shear φ)) y = 1 + pd3 φ 0 (spat3 y) := by
  have hdet : (gPull (shear φ) y).det = -(1 + pd3 φ 0 (spat3 y)) ^ 2 := by
    rw [gPull_shear_matrix hφ, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
    ring
  simp only [sqrtg, hdet, neg_neg]
  exact Real.sqrt_sq (le_of_lt (hpos (spat3 y)))

private lemma inv_gPull_shear {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hpos : ∀ ξ, 0 < 1 + pd3 φ 0 ξ) (y : Pt) :
    (gPull (shear φ) y)⁻¹ =
      let a := 1 + pd3 φ 0 (spat3 y)
      let b := pd3 φ 1 (spat3 y)
      let c := pd3 φ 2 (spat3 y)
      !![-(1 + b ^ 2 + c ^ 2) / a ^ 2, b / a, c / a, 0;
         b / a, -1, 0, 0;
         c / a, 0, -1, 0;
         0, 0, 0, 1] := by
  have ha := (hpos (spat3 y)).ne'
  apply Matrix.inv_eq_right_inv
  rw [gPull_shear_matrix hφ]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [ha] <;> ring

private lemma chr23_shear {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hpos : ∀ ξ, 0 < 1 + pd3 φ 0 ξ) (y : Pt) (μ ν τ : Fin 4) :
    chr23 (gPull (shear φ)) μ ν τ y =
      if τ = 0 then pd2 (fun z => φ (spat3 z)) μ ν y / (1 + pd3 φ 0 (spat3 y)) else 0 := by
  have hd := hφ.differentiable (by norm_num)
  have h0 : pd (fun z => φ (spat3 z)) 0 y = pd3 φ 0 (spat3 y) :=
    pd_spat3_castSucc (hd (spat3 y)) 0
  have h1 : pd (fun z => φ (spat3 z)) 1 y = pd3 φ 1 (spat3 y) :=
    pd_spat3_castSucc (hd (spat3 y)) 1
  have h2 : pd (fun z => φ (spat3 z)) 2 y = pd3 φ 2 (spat3 y) :=
    pd_spat3_castSucc (hd (spat3 y)) 2
  have ha := (hpos (spat3 y)).ne'
  simp only [chr23, br_shear hφ, gup_apply, inv_gPull_shear hφ hpos, Fin.sum_univ_four]
  fin_cases τ <;> simp [h0, h1, h2, pd_spat3_time] <;> field_simp [ha] <;> ring

private lemma pd2_spat3_castSucc {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (y : Pt) (i j : Fin 3) :
    pd2 (fun z => φ (spat3 z)) i.castSucc j.castSucc y =
      pd3 (pd3 φ i) j (spat3 y) := by
  have he : pd (fun z => φ (spat3 z)) i.castSucc = fun z => pd3 φ i (spat3 z) :=
    funext fun z => pd_spat3_castSucc (hφ.differentiable (by norm_num) (spat3 z)) i
  unfold pd2
  rw [he]
  exact pd_spat3_castSucc ((contDiff_pd3 hφ i).differentiable (by norm_num) (spat3 y)) j

private lemma pd2_spat3_time (φ : (Fin 3 → ℝ) → ℝ) (y : Pt) (i : Fin 4) :
    pd2 (fun z => φ (spat3 z)) 3 i y = 0 := by
  have he : pd (fun z => φ (spat3 z)) 3 = fun _ => 0 := funext (pd_spat3_time φ)
  simp only [pd2, he, pd_const]

private lemma pd2_spat3_time_right {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (y : Pt) (i : Fin 4) : pd2 (fun z => φ (spat3 z)) i 3 y = 0 := by
  have hf : ContDiffAt ℝ 2 (fun z => φ (spat3 z)) y :=
    ((hφ.comp contDiff_spat3).of_le (by norm_num)).contDiffAt
  rw [pd2_comm hf, pd2_spat3_time]

private lemma Pbr_shear {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hpos : ∀ ξ, 0 < 1 + pd3 φ 0 ξ) (y : Pt) :
    Pbr (gPull (shear φ)) y =
      (pd2 (fun z => φ (spat3 z)) 0 0 y * pd2 (fun z => φ (spat3 z)) 1 1 y +
        pd2 (fun z => φ (spat3 z)) 0 0 y * pd2 (fun z => φ (spat3 z)) 2 2 y -
        pd2 (fun z => φ (spat3 z)) 0 1 y ^ 2 - pd2 (fun z => φ (spat3 z)) 0 2 y ^ 2) /
        (1 + pd3 φ 0 (spat3 y)) ^ 2 := by
  have hf : ContDiffAt ℝ 2 (fun z => φ (spat3 z)) y :=
    ((hφ.comp contDiff_spat3).of_le (by norm_num)).contDiffAt
  have ha := (hpos (spat3 y)).ne'
  simp [Pbr, chr23_shear hφ hpos, gup_apply, inv_gPull_shear hφ hpos, Fin.sum_univ_four,
    pd2_spat3_time, pd2_spat3_time_right hφ]
  rw [pd2_comm hf 1 0, pd2_comm hf 2 0]
  field_simp [ha]
  ring

private lemma gfd_shear_time {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (y : Pt) (μ ν : Fin 4) : gfd (gPull (shear φ)) 3 y μ ν = 0 := by
  have hg (z : Pt) : gPull (shear φ) z = gPull (shear φ) (pt3 (spat3 z) 0) := by
    rw [gPull_shear_matrix hφ, gPull_shear_matrix hφ]
    have hs : spat3 (pt3 (spat3 z) 0) = spat3 z := by
      ext i
      fin_cases i <;> rfl
    rw [hs]
  have he : (fun z => gf (gPull (shear φ)) z μ ν) =
      fun z => gf (gPull (shear φ)) (pt3 (spat3 z) 0) μ ν := by
    funext z
    unfold gf sqrtg
    rw [hg z]
  unfold gfd
  rw [he]
  exact pd_spat3_time (fun ξ => gf (gPull (shear φ)) (pt3 ξ 0) μ ν) y

/-- The pointwise identity of `EqEmpty451`: 𝔘⁴₄ of the empty world in the chart `shear φ` is `dens451`. -/
theorem U16_shear (κ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (hκ : κ ≠ 0) (hφ : ContDiff ℝ 3 φ)
    (hpos : ∀ ξ, 0 < 1 + pd3 φ 0 ξ) (y : Pt) :
    U16 κ 0 0 (gPull (shear φ)) uRest 3 3 y = dens451 κ φ (spat3 y) := by
  have h00 : pd2 (fun z => φ (spat3 z)) 0 0 y = pd3 (pd3 φ 0) 0 (spat3 y) :=
    pd2_spat3_castSucc hφ y 0 0
  have h11 : pd2 (fun z => φ (spat3 z)) 1 1 y = pd3 (pd3 φ 1) 1 (spat3 y) :=
    pd2_spat3_castSucc hφ y 1 1
  have h22 : pd2 (fun z => φ (spat3 z)) 2 2 y = pd3 (pd3 φ 2) 2 (spat3 y) :=
    pd2_spat3_castSucc hφ y 2 2
  have h01 : pd2 (fun z => φ (spat3 z)) 0 1 y = pd3 (pd3 φ 0) 1 (spat3 y) :=
    pd2_spat3_castSucc hφ y 0 1
  have h02 : pd2 (fun z => φ (spat3 z)) 0 2 y = pd3 (pd3 φ 0) 2 (spat3 y) :=
    pd2_spat3_castSucc hφ y 0 2
  have ha := (hpos (spat3 y)).ne'
  simp only [U16, Tfr, mul_zero, t1, GstarL, zero_div, zero_mul, add_zero, zero_add,
    t2, gfd_shear_time hφ, sum_const_zero, sub_zero, dl, ↓reduceIte, mul_one,
    GstarP, sqrtg_shear hφ hpos, Pbr_shear hφ hpos, h00, h11, h22, h01, h02, dens451]
  field_simp [hκ, ha]

end PartC

/-! ## D: the empty B, the integral and the distributions -/

section PartD

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open scoped ContDiff

private lemma contDiff_pd3' {f : (Fin 3 → ℝ) → ℝ} {m n : ℕ∞ω}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (i : Fin 3) :
    ContDiff ℝ m (pd3 f i) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

private lemma compact_pd3 {f : (Fin 3 → ℝ) → ℝ}
    (hf : HasCompactSupport f) (i : Fin 3) : HasCompactSupport (pd3 f i) :=
  hf.fderiv_apply ℝ (Pi.single i 1)

private lemma pd3_add {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd3 (fun y => f y + g y) i x = pd3 f i x + pd3 g i x := by
  simp only [pd3, fderiv_fun_add hf hg, _root_.add_apply]

private lemma pd3_mul {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd3 (fun y => f y * g y) i x = f x * pd3 g i x + g x * pd3 f i x := by
  simp only [pd3, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]

private lemma pd3_comm {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin 3) (x : Fin 3 → ℝ) : pd3 (pd3 f i) j x = pd3 (pd3 f j) i x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1) =
    fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _),
    fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simpa using (hf.contDiffAt.isSymmSndFDerivAt (x := x) (by norm_num)).eq (Pi.single j 1) (Pi.single i 1)

private lemma integral_pd3_eq_zero {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin 3) :
    ∫ x, pd3 f i x = 0 := by
  have hdf : Continuous (pd3 f i) := (contDiff_pd3' hf (m := 0) (by norm_num) i).continuous
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : Fin 3 → ℝ => (1 : ℝ)) (f' := fun _ => (0 : ℝ))
    (g := f) (g' := pd3 f i) (v := Pi.single i 1) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simp) (by simpa using hdf.integrable_of_hasCompactSupport (compact_pd3 hc i))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => by rw [HasLineDerivAt]; exact hasDerivAt_const _ _)
    (fun x _ => (hf.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt _)
  simpa using h

private lemma continuous_dens451 {κ : ℝ} {φ : (Fin 3 → ℝ) → ℝ}
    (hκ : κ ≠ 0) (hφ : ContDiff ℝ 3 φ) (hp : ∀ x, 0 < 1 + pd3 φ 0 x) :
    Continuous (dens451 κ φ) := by
  have h1 (i : Fin 3) : ContDiff ℝ 2 (pd3 φ i) := contDiff_pd3' hφ (by norm_num) i
  have h2 (i j : Fin 3) : Continuous (pd3 (pd3 φ i) j) :=
    (contDiff_pd3' (h1 i) (m := 1) (by norm_num) j).continuous
  exact (((h2 0 0).mul (h2 1 1) |>.add ((h2 0 0).mul (h2 2 2))).sub
    ((h2 0 1).pow 2) |>.sub ((h2 0 2).pow 2)).div
    (continuous_const.mul (continuous_const.add (h1 0).continuous))
    (fun x => mul_ne_zero (mul_ne_zero (by norm_num) hκ) (ne_of_gt (hp x)))

private lemma compact_dens451 (κ : ℝ) {φ : (Fin 3 → ℝ) → ℝ}
    (hc : HasCompactSupport φ) : HasCompactSupport (dens451 κ φ) := by
  have h2 (i j : Fin 3) := compact_pd3 (compact_pd3 hc i) j
  have hn := ((h2 0 0).mul_right (f' := pd3 (pd3 φ 1) 1)).add
    ((h2 0 0).mul_right (f' := pd3 (pd3 φ 2) 2))
  have hn := (hn.sub ((h2 0 1).mul_right (f' := pd3 (pd3 φ 0) 1))).sub
    ((h2 0 2).mul_right (f' := pd3 (pd3 φ 0) 2))
  unfold dens451
  simpa only [pow_two, div_eq_mul_inv, Pi.mul_def, Pi.add_def, Pi.sub_def] using
    hn.mul_right (f' := fun x => (2 * κ * (1 + pd3 φ 0 x))⁻¹)

private lemma integral_dens451_eq_zero {κ : ℝ} {φ : (Fin 3 → ℝ) → ℝ}
    (hκ : κ ≠ 0) (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ)
    (hp : ∀ x, 0 < 1 + pd3 φ 0 x) : ∫ x, dens451 κ φ x = 0 := by
  let L := fun x => Real.log (1 + pd3 φ 0 x)
  have h1 (i : Fin 3) : ContDiff ℝ 2 (pd3 φ i) := contDiff_pd3' hφ (by norm_num) i
  have hL : ContDiff ℝ 2 L :=
    (contDiff_const.add (h1 0)).log (fun x => ne_of_gt (hp x))
  have hdL (i : Fin 3) : ContDiff ℝ 1 (pd3 L i) := contDiff_pd3' hL (by norm_num) i
  have dL (i : Fin 3) (x : Fin 3 → ℝ) :
      pd3 L i x = pd3 (pd3 φ 0) i x / (1 + pd3 φ 0 x) := by
    have hd := ((h1 0).differentiable (by norm_num) x)
    change fderiv ℝ (fun y => Real.log (1 + pd3 φ 0 y)) x (Pi.single i 1) = _
    rw [(((hasFDerivAt_const (1 : ℝ) x).fun_add hd.hasFDerivAt).log (ne_of_gt (hp x))).fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, zero_add]
    change (1 + pd3 φ 0 x)⁻¹ * pd3 (pd3 φ 0) i x = _
    rw [div_eq_mul_inv, mul_comm]
  let F := fun (j k : Fin 3) x => pd3 φ j x * pd3 L k x
  have hF (j k : Fin 3) : ContDiff ℝ 1 (F j k) :=
    ((h1 j).of_le (by norm_num)).mul (hdL k)
  have cF (j k : Fin 3) : HasCompactSupport (F j k) := (compact_pd3 hc j).mul_right
  have dF (j k i : Fin 3) (x : Fin 3 → ℝ) :
      pd3 (F j k) i x = pd3 φ j x * pd3 (pd3 L k) i x +
        pd3 L k x * pd3 (pd3 φ j) i x :=
    pd3_mul ((h1 j).differentiable (by norm_num) x)
      ((hdL k).differentiable (by norm_num) x) i
  have key (x : Fin 3 → ℝ) :
      dens451 κ φ x = (pd3 (F 1 0) 1 x - pd3 (F 1 1) 0 x +
        (pd3 (F 2 0) 2 x - pd3 (F 2 2) 0 x)) / (2 * κ) := by
    rw [dF, dF, dF, dF, pd3_comm hL 0 1, pd3_comm hL 0 2]
    rw [pd3_comm (hφ.of_le (by norm_num)) 1 0,
      pd3_comm (hφ.of_le (by norm_num)) 2 0]
    simp only [dL, dens451]
    field_simp [ne_of_gt (hp x), hκ]
    ring
  have hi (j k i : Fin 3) : Integrable (pd3 (F j k) i) :=
    (contDiff_pd3' (hF j k) (m := 0) (by norm_num) i).continuous.integrable_of_hasCompactSupport
      (compact_pd3 (cF j k) i)
  simp_rw [key]
  have ha : Integrable (fun x => pd3 (F 1 0) 1 x - pd3 (F 1 1) 0 x) :=
    (hi 1 0 1).sub (hi 1 1 0)
  have hb : Integrable (fun x => pd3 (F 2 0) 2 x - pd3 (F 2 2) 0 x) :=
    (hi 2 0 2).sub (hi 2 2 0)
  rw [integral_div, integral_add ha hb, integral_sub (hi 1 0 1) (hi 1 1 0),
    integral_sub (hi 2 0 2) (hi 2 2 0)]
  simp only [integral_pd3_eq_zero (hF _ _) (cF _ _), sub_self, add_zero, zero_div]

private lemma spat3_pt3 (ξ : Fin 3 → ℝ) (t : ℝ) : spat3 (pt3 ξ t) = ξ := by
  ext i
  fin_cases i <;> rfl

private lemma spat3_vec (a b c d : ℝ) : spat3 ![a, b, c, d] = ![a, b, c] := by
  ext i
  fin_cases i <;> rfl

private lemma shear_line_bijective {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ)
    (hp : ∀ ξ, 0 < 1 + pd3 φ 0 ξ) (u v : ℝ) :
    Function.Bijective (fun s => s + φ ![s, u, v]) := by
  have hl (s : ℝ) : HasDerivAt (fun r : ℝ => ![r, u, v]) (Pi.single 0 1) s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [hasDerivAt_id', hasDerivAt_const]
  have hd (s : ℝ) : HasDerivAt (fun r => r + φ ![r, u, v])
      (1 + pd3 φ 0 ![s, u, v]) s :=
    (hasDerivAt_id s).fun_add
      ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hl s))
  refine ⟨(strictMono_of_hasDerivAt_pos hd (fun s => hp _)).injective, ?_⟩
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  intro z
  apply intermediate_value_univ (z - C - 1) (z + C + 1)
    (continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt))
  constructor
  · have h := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hC ![z - C - 1, u, v])).2
    linarith only [h]
  · have h := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hC ![z + C + 1, u, v])).1
    linarith only [h]

private lemma bijective_shear {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ)
    (hp : ∀ ξ, 0 < 1 + pd3 φ 0 ξ) : Function.Bijective (shear φ) := by
  constructor
  · intro x y hxy
    have h1 : x 1 = y 1 := by simpa [shear] using congrFun hxy 1
    have h2 : x 2 = y 2 := by simpa [shear] using congrFun hxy 2
    have h3 : x 3 = y 3 := by simpa [shear] using congrFun hxy 3
    have sp (z : Pt) : spat3 z = ![z 0, z 1, z 2] := by
      ext i
      fin_cases i <;> rfl
    have h0 : x 0 = y 0 := (shear_line_bijective hφ hc hp (x 1) (x 2)).1 (by
      simpa [shear, sp, h1, h2] using congrFun hxy 0)
    ext i
    fin_cases i <;> assumption
  · intro y
    obtain ⟨s, hs⟩ := (shear_line_bijective hφ hc hp (y 1) (y 2)).2 (y 0)
    refine ⟨![s, y 1, y 2, y 3], ?_⟩
    ext i
    fin_cases i
    · change s + φ (spat3 ![s, y 1, y 2, y 3]) = y 0
      rw [spat3_vec]
      exact hs
    · rfl
    · rfl
    · rfl

private lemma shear_outside {φ : (Fin 3 → ℝ) → ℝ} (y : Pt)
    (hy : spat3 y ∉ tsupport φ) : shear φ y = y ∧ gPull (shear φ) y = etaG := by
  have hsp : Continuous spat3 := continuous_pi fun i => continuous_apply (Fin.castSucc i)
  have he : shear φ =ᶠ[𝓝 y] id :=
    (((notMem_tsupport_iff_eventuallyEq.mp hy).comp_tendsto hsp.continuousAt.tendsto)).mono
      (fun z hz => by
        change φ (spat3 z) = 0 at hz
        ext i
        fin_cases i <;> simp [shear, hz])
  refine ⟨he.eq_of_nhds, ?_⟩
  have hd (i j : Fin 4) : pd (fun z => shear φ z i) j y = if i = j then 1 else 0 := by
    rw [Einstein1915.Nov4.pd_eq_of_eventuallyEq
      (he.mono fun z hz => congrFun hz i) j]
    exact Einstein1915.Nov18.pd_coord y i j
  ext μ ν
  simp only [gPull, Matrix.of_apply, hd]
  fin_cases μ <;> fin_cases ν <;> norm_num [Fin.sum_univ_four, etaG]

/-- The empty B of pp. 451–452. -/
theorem eqEmpty451 : EqEmpty451 := by
  intro κ φ hκ hφ hc hp
  refine ⟨bijective_shear hφ hc hp, shear_outside, U16_shear κ φ hκ hφ hp, ?_⟩
  intro t
  have he : (fun ξ => U16 κ 0 0 (gPull (shear φ)) uRest 3 3 (pt3 ξ t)) = dens451 κ φ := by
    funext ξ
    rw [U16_shear κ φ hκ hφ hp, spat3_pt3]
  constructor
  · rw [he]
    exact (continuous_dens451 hκ hφ hp).integrable_of_hasCompactSupport (compact_dens451 κ hc)
  · change (∫ ξ in Set.univ, U16 κ 0 0 (gPull (shear φ)) uRest 3 3 (pt3 ξ t)) = 0
    rw [Measure.restrict_univ, he]
    exact integral_dens451_eq_zero hκ hφ hc hp

private lemma pd3_const (r : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    pd3 (fun _ => r) i x = 0 := by simp [pd3]

private lemma pd3_coord (j i : Fin 3) (x : Fin 3 → ℝ) :
    pd3 (fun z : Fin 3 → ℝ => z j) i x = if j = i then 1 else 0 := by
  rw [pd3, (hasFDerivAt_apply j x).fderiv]
  simp [Pi.single_apply]

private lemma pd3_sub {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd3 (fun y => f y - g y) i x = pd3 f i x - pd3 g i x := by
  simp only [pd3, fderiv_fun_sub hf hg, _root_.sub_apply]

private lemma pd3_const_mul {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (r : ℝ) (i : Fin 3) :
    pd3 (fun y => r * f y) i x = r * pd3 f i x := by
  simp only [pd3, fderiv_const_mul hf r, _root_.smul_apply, smul_eq_mul]

private lemma pd3_sq {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pd3 (fun y => f y ^ 2) i x = 2 * f x * pd3 f i x := by
  simp only [pd3, fderiv_fun_pow 2 hf, _root_.smul_apply, smul_eq_mul]
  simp only [Nat.reduceSub, pow_one, two_smul]
  ring

private lemma pd3_affine (r a : ℝ) (j i : Fin 3) (x : Fin 3 → ℝ) :
    pd3 (fun z : Fin 3 → ℝ => r * (z j - a)) i x = r * (if j = i then 1 else 0) := by
  rw [pd3_const_mul (by fun_prop), pd3_sub (by fun_prop) (by fun_prop),
    pd3_coord, pd3_const, sub_zero]

private lemma dens451_quadratic (κ d : ℝ) (x₀ : Fin 3 → ℝ) (_hκ : κ ≠ 0) :
    dens451 κ (fun x : Fin 3 → ℝ => (x 0 - x₀ 0) ^ 2 + d * (x 1 - x₀ 1) ^ 2) x₀ = 2 * d / κ := by
  let q := fun x : Fin 3 → ℝ => (x 0 - x₀ 0) ^ 2 + d * (x 1 - x₀ 1) ^ 2
  have dq (i : Fin 3) : pd3 q i = fun x =>
      2 * (x 0 - x₀ 0) * (if 0 = i then 1 else 0) +
      d * (2 * (x 1 - x₀ 1) * (if 1 = i then 1 else 0)) := by
    funext x
    dsimp [q]
    rw [pd3_add (by fun_prop) (by fun_prop), pd3_const_mul (by fun_prop),
      pd3_sq (by fun_prop), pd3_sq (by fun_prop),
      pd3_sub (by fun_prop) (by fun_prop), pd3_sub (by fun_prop) (by fun_prop),
      pd3_coord, pd3_coord, pd3_const, pd3_const]
    simp only [sub_zero]
  have dq0 : pd3 q 0 = fun x => 2 * (x 0 - x₀ 0) := by simpa using dq 0
  have dq1 : pd3 q 1 = fun x => (2 * d) * (x 1 - x₀ 1) := by
    simpa [mul_assoc, mul_left_comm] using dq 1
  have dq2 : pd3 q 2 = fun _ => 0 := by simpa using dq 2
  change dens451 κ q x₀ = _
  simp only [dens451, dq0, dq1, dq2, pd3_affine, pd3_const]
  norm_num
  ring

private lemma dens451_congr_nhds {κ : ℝ} {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (h : f =ᶠ[𝓝 x] g) : dens451 κ f x = dens451 κ g x := by
  have hp (i : Fin 3) : pd3 f i =ᶠ[𝓝 x] pd3 g i :=
    (h.fderiv (𝕜 := ℝ)).mono fun y hy => congrArg (fun L => L (Pi.single i 1)) hy
  have h2 (i j : Fin 3) : pd3 (pd3 f i) j x = pd3 (pd3 g i) j x :=
    congrArg (fun L => L (Pi.single j 1)) ((hp i).fderiv_eq (𝕜 := ℝ))
  simp only [dens451, h2, (hp 0).eq_of_nhds]

private lemma opposite_sign_dens451 {κ c : ℝ} {φ : (Fin 3 → ℝ) → ℝ} {x₀ : Fin 3 → ℝ}
    (hκ : κ ≠ 0) (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ)
    (hp : ∀ x, 0 < 1 + pd3 φ 0 x) (hx : dens451 κ φ x₀ = c) (hcn : c ≠ 0) :
    ∃ x, c * dens451 κ φ x < 0 := by
  by_contra hn
  push Not at hn
  have hi : Integrable (fun x => c * dens451 κ φ x) (volume : Measure (Fin 3 → ℝ)) :=
    ((continuous_dens451 hκ hφ hp).integrable_of_hasCompactSupport
    (compact_dens451 κ hc)).const_mul c
  have hz : (fun x => c * dens451 κ φ x) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hn hi).mp (by
      rw [integral_const_mul, integral_dens451_eq_zero hκ hφ hc hp, mul_zero])
  have he := MeasureTheory.Measure.eq_of_ae_eq hz (continuous_const.mul (continuous_dens451 hκ hφ hp))
    continuous_const
  have hx' := congrFun he x₀
  rw [hx] at hx'
  exact (mul_ne_zero hcn hcn) hx'

private lemma exists_admissible_quadratic (d : ℝ) (x₀ : Fin 3 → ℝ) :
    ∃ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 3 φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 < 1 + pd3 φ 0 x) ∧
      φ =ᶠ[𝓝 x₀] (fun x => (x 0 - x₀ 0) ^ 2 + d * (x 1 - x₀ 1) ^ 2) := by
  let b : ContDiffBump (0 : Fin 3 → ℝ) := default
  let ψ := fun z : Fin 3 → ℝ => (z 0 ^ 2 + d * z 1 ^ 2) * b z
  have hψ : ContDiff ℝ 3 ψ := by
    exact (by fun_prop : ContDiff ℝ 3 (fun z : Fin 3 → ℝ => z 0 ^ 2 + d * z 1 ^ 2)).mul
      b.contDiff
  have hcψ : HasCompactSupport ψ := b.hasCompactSupport.mul_left
  obtain ⟨C, hC⟩ := (compact_pd3 hcψ 0).exists_bound_of_continuous
    (contDiff_pd3' hψ (m := 2) (by norm_num) 0).continuous
  have hCn : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hden : 0 < C + 1 := by linarith only [hCn]
  let R := 1 / (C + 1)
  have hR : 0 < R := one_div_pos.mpr hden
  have hRn : R ≠ 0 := ne_of_gt hR
  have hRm : R * (C + 1) = 1 := by dsimp [R]; field_simp
  have hRC : R * C < 1 := by nlinarith only [hRm, hR]
  let F := fun x : Fin 3 → ℝ => R⁻¹ • (x - x₀)
  have hF : ContDiff ℝ 3 F := by dsimp [F]; fun_prop
  have dF (x : Fin 3 → ℝ) :
      HasFDerivAt F (R⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) x :=
    ((hasFDerivAt_id x).sub_const x₀).fun_const_smul R⁻¹
  let φ := fun x => R ^ 2 * ψ (F x)
  have hφ : ContDiff ℝ 3 φ := contDiff_const.mul (hψ.comp hF)
  have hcφ : HasCompactSupport φ := by
    have hcF : HasCompactSupport (fun x => ψ (F x)) :=
      (hcψ.comp_smul (inv_ne_zero hRn)).comp_homeomorph (Homeomorph.subRight x₀)
    exact hcF.mul_left
  have dp (x : Fin 3 → ℝ) : pd3 φ 0 x = R * pd3 ψ 0 (F x) := by
    have hd := (((hψ.differentiable (by norm_num) (F x)).hasFDerivAt).comp x (dF x)).const_mul (R ^ 2)
    change fderiv ℝ (fun y => R ^ 2 * ψ (F y)) x (Pi.single 0 1) = _
    rw [show fderiv ℝ (fun y => R ^ 2 * ψ (F y)) x = _ from hd.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul]
    change R ^ 2 * (R⁻¹ * pd3 ψ 0 (F x)) = _
    field_simp
  have hp (x : Fin 3 → ℝ) : 0 < 1 + pd3 φ 0 x := by
    have hb : |pd3 ψ 0 (F x)| ≤ C := by simpa only [Real.norm_eq_abs] using hC (F x)
    have hl := (abs_le.mp hb).1
    rw [dp]
    have hm := mul_le_mul_of_nonneg_left hl (le_of_lt hR)
    nlinarith only [hm, hRC]
  refine ⟨φ, hφ, hcφ, hp, ?_⟩
  have hF0 : F x₀ = 0 := by simp [F]
  have he : (fun x => b (F x)) =ᶠ[𝓝 x₀] (fun _ => (1 : ℝ)) :=
    b.eventuallyEq_one.comp_tendsto (by simpa only [hF0] using (hF.continuous.continuousAt (x := x₀)).tendsto)
  filter_upwards [he] with x hx
  dsimp [φ, ψ]
  rw [hx, mul_one]
  simp only [F, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp

/-- "die verschiedensten Energieverteilungen". -/
theorem eqEmpty451w : EqEmpty451w := by
  intro κ hκ x₀ c
  obtain ⟨φ, hφ, hc, hp, he⟩ := exists_admissible_quadratic (c * κ / 2) x₀
  have hx : dens451 κ φ x₀ = c := by
    rw [dens451_congr_nhds he, dens451_quadratic κ (c * κ / 2) x₀ (ne_of_gt hκ)]
    field_simp
  exact ⟨φ, hφ, hc, hp, hx, opposite_sign_dens451 (ne_of_gt hκ) hφ hc hp hx⟩

end PartD

/-! ## R: (25) with J₄ named -/

section PartR

open MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)

/-- The last conjunct of (25) with J₄ named as leg 53 defines it, `Jsig U univ 3 t`, for any complex U with 𝔘⁴₄ = U 3 3:
"M = ∫𝔘⁴₄ dx₁dx₂dx₃ = J₄". -/
theorem eq25_J4 (U : Fin 4 → Fin 4 → Pt → ℝ) (F : Fin 4 → Pt → ℝ) (M J₀ : ℝ) (Φ : ℝ → ℝ)
    (hF : ∀ α, ContDiff ℝ 1 (F α)) (hlaw : ∀ x, ∑ α, pd (F α) α x = -U 3 3 x)
    (hflux : TendstoUniformly
      (fun L t => faceSum24 (fun i ξ => F (Fin.castSucc i) (pt3 ξ t)) (fun _ => -L) (fun _ => L))
      (fun _ => -M) atTop)
    (hu : TendstoUniformly (fun L t => ∫ ξ in cube3 L, U 3 3 (pt3 ξ t)) (fun _ => J₀) atTop)
    (hΦ : ∀ t, Tendsto (fun L => ∫ ξ in cube3 L, F 3 (pt3 ξ t)) atTop (𝓝 (Φ t)))
    (hb : ∃ B, ∀ t, |Φ t| ≤ B) (hi : ∀ t, Integrable (fun ξ => U 3 3 (pt3 ξ t))) (t : ℝ) :
    Jsig U Set.univ 3 t = M := by
  have h := (eq25 F (U 3 3) M J₀ Φ hF hlaw hflux hu hΦ hb).2.2 hi t
  unfold Jsig JN
  rw [setIntegral_univ]
  exact h

end PartR

end Einstein1918.Energiesatz
