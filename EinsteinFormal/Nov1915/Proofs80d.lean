import EinsteinFormal.Nov1915.Proofs80c
import EinsteinFormal.Nov1915.Statements80d

/-!
# Proofs of the statements of leg 80d (11 and 25 November 1915)

Proves `EinsteinFormal.Nov1915.Statements80d`. For a positive density ρ on a product of intervals, x'₁ = ∫ρ dx₁ with the
other coordinates kept is one-to-one with ∂x'/∂x of determinant ρ (`exists_coords`). With ρ = √−g this gives √−g' = 1;
with ρ the exponential of the quadratic Taylor polynomial of lg √−g at x, it gives √−g' = 1 to the second order at x.
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11 Filter Topology Set
open scoped ContDiff

/-- `x` with its first coordinate replaced by `s`. -/
def slot (x : Pt) (s : ℝ) : Pt := fun i => if i = 0 then s else x i

theorem slot_self (x : Pt) : slot x (x 0) = x := by
  funext i; by_cases h : i = 0 <;> simp [slot, h]

theorem slot_slot (x : Pt) (s u : ℝ) : slot (slot x s) u = slot x u := by
  funext i; by_cases h : i = 0 <;> simp [slot, h]

theorem slot_zero (x : Pt) (s : ℝ) : slot x s 0 = s := by simp [slot]

theorem coord_contDiff {n : WithTop ℕ∞} (i : Fin 4) : ContDiff ℝ n (fun x : Pt => x i) :=
  contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i

theorem slot_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n (fun p : Pt × ℝ => slot p.1 p.2) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases h : i = 0
  · simpa [slot, h] using contDiff_snd
  · have := (coord_contDiff (n := n) i).comp (contDiff_fst (E := Pt) (F := ℝ))
    simpa [slot, h, Function.comp_def] using this

theorem slot_mem {I : Fin 4 → Set ℝ} {x : Pt} (hx : x ∈ univ.pi I) {s : ℝ} (hs : s ∈ I 0) :
    slot x s ∈ univ.pi I := by
  intro i _
  by_cases h : i = 0
  · subst h; simpa [slot] using hs
  · simpa [slot, h] using hx i trivial

theorem slot_hasDerivAt (x : Pt) (s : ℝ) : HasDerivAt (slot x) (Pi.single 0 1) s := by
  refine hasDerivAt_pi.2 fun i => ?_
  by_cases h : i = 0
  · subst h; simpa [slot] using hasDerivAt_id' s
  · simpa [slot, h] using hasDerivAt_const s (x i)

/-- A function with ∂G/∂x₁ = ρ on a box, of the class of ρ, and zero where x₁ = c₁. -/
theorem exists_prim {I : Fin 4 → Set ℝ} (hI : ∀ i, IsOpen (I i)) (hC : ∀ i, (I i).OrdConnected)
    {ρ : Pt → ℝ} {n : ℕ∞} (hρ : ContDiffOn ℝ n ρ (univ.pi I)) {c : Pt} (hc : c ∈ univ.pi I) :
    ∃ G : Pt → ℝ, ContDiffOn ℝ n G (univ.pi I) ∧
      (∀ x ∈ univ.pi I, HasDerivAt (fun s => G (slot x s)) (ρ x) (x 0)) ∧ ∀ x, x 0 = c 0 → G x = 0 := by
  have hB : IsOpen (univ.pi I) := isOpen_set_pi finite_univ fun i _ => hI i
  refine ⟨fun x => (x 0 - c 0) * ∫ t in (0 : ℝ)..1, ρ (slot x (c 0 + (x 0 - c 0) * t)), ?_, ?_,
    fun x hx => by simp [hx]⟩
  · refine ContDiffOn.mul ((coord_contDiff 0).sub contDiff_const).contDiffOn ?_
    refine ContDiffOn.parametric_intervalIntegral (f := fun x t => ρ (slot x (c 0 + (x 0 - c 0) * t))) hB ?_
    have hm : ContDiff ℝ n (fun p : Pt × ℝ => slot p.1 (c 0 + (p.1 0 - c 0) * p.2)) :=
      slot_contDiff.comp (contDiff_fst.prodMk (contDiff_const.add
        ((((coord_contDiff 0).comp contDiff_fst).sub contDiff_const).mul contDiff_snd)))
    refine hρ.comp hm.contDiffOn ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    refine slot_mem hx ?_
    have h := (hC 0).convex (hc 0 trivial) (hx 0 trivial) (sub_nonneg.2 ht.2) ht.1 (by ring)
    simp only [smul_eq_mul] at h
    convert h using 1; ring
  · intro x hx
    have hco : ContinuousOn (fun u => ρ (slot x u)) (I 0) :=
      hρ.continuousOn.comp (slot_contDiff (n := 0) |>.continuous.comp (by fun_prop : Continuous fun u : ℝ => (x, u))).continuousOn
        fun u hu => slot_mem hx hu
    have hsub : uIcc (c 0) (x 0) ⊆ I 0 := (hC 0).uIcc_subset (hc 0 trivial) (hx 0 trivial)
    have hF := intervalIntegral.integral_hasDerivAt_right (hco.mono hsub).intervalIntegrable
      (hco.stronglyMeasurableAtFilter (hI 0) (x 0) (hx 0 trivial)) (hco.continuousAt ((hI 0).mem_nhds (hx 0 trivial)))
    rw [slot_self] at hF
    refine hF.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    have := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (fun u => ρ (slot x u)) (s - c 0) (c 0)
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at this
    simp only [slot_slot, slot_zero, this]

theorem jac_apply_eq {φ : Pt → Pt} {y : Pt} (h : DifferentiableAt ℝ φ y) (μ a : Fin 4) :
    jac φ y μ a = fderiv ℝ φ y (Pi.single a 1) μ := by
  have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).hasFDerivAt.comp y h.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => φ z μ) y (Pi.single a 1) = _
  exact congrArg (fun L : Pt →L[ℝ] ℝ => L (Pi.single a 1)) this

theorem jac_eq_toMatrix {φ : Pt → Pt} {y : Pt} (h : DifferentiableAt ℝ φ y) :
    jac φ y = LinearMap.toMatrix' (fderiv ℝ φ y : Pt →ₗ[ℝ] Pt) := by
  ext μ a
  rw [jac_apply_eq h, LinearMap.toMatrix'_apply]
  congr 2

/-- New coordinates on a whole box whose Jacobian determinant is the reciprocal of a given positive density ρ. Where the first
derivatives of ρ vanish at c, the second derivatives of the substitution vanish at the point of c. -/
theorem exists_coords_at {I : Fin 4 → Set ℝ} (hI : ∀ i, IsOpen (I i)) (hC : ∀ i, (I i).OrdConnected)
    {ρ : Pt → ℝ} {n : ℕ∞} (hn : 1 ≤ n) (hρ : ContDiffOn ℝ n ρ (univ.pi I)) (hpos : ∀ x ∈ univ.pi I, 0 < ρ x)
    {c : Pt} (hc : c ∈ univ.pi I) :
    ∃ (V : Set Pt) (φ : Pt → Pt), IsOpen V ∧ BijOn φ V (univ.pi I) ∧ (∀ a, ContDiffOn ℝ n (fun z => φ z a) V) ∧
      (∀ y ∈ V, (jac φ y).det = (ρ (φ y))⁻¹) ∧
      (2 ≤ n → (∀ b, pd ρ b c = 0) → ∃ y₀ ∈ V, φ y₀ = c ∧ ∀ μ a b, pd2 (fun z => φ z μ) a b y₀ = 0) := by
  have hB : IsOpen (univ.pi I) := isOpen_set_pi finite_univ fun i _ => hI i
  obtain ⟨G, hG, hGd, hG0⟩ := exists_prim hI hC hρ hc
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
    exact_mod_cast this
  set F : Pt → Pt := fun x => slot x (G x) with hFdef
  have hF : ∀ x ∈ univ.pi I, ContDiffAt ℝ n F x := fun x hx =>
    ContDiffAt.comp (g := fun p : Pt × ℝ => slot p.1 p.2) (f := fun x => (x, G x)) x slot_contDiff.contDiffAt
      (contDiffAt_id.prodMk (hG.contDiffAt (hB.mem_nhds hx)))
  have hdF : ∀ x ∈ univ.pi I, DifferentiableAt ℝ F x := fun x hx => (hF x hx).differentiableAt hn0
  -- the Jacobian determinant of F is ρ
  have hjF : ∀ x ∈ univ.pi I, (jac F x).det = ρ x := by
    intro x hx
    have h0 : jac F x 0 0 = ρ x := by
      have hGx : DifferentiableAt ℝ G x := (hG.contDiffAt (hB.mem_nhds hx)).differentiableAt hn0
      have h1 : HasFDerivAt G (fderiv ℝ G x) (slot x (x 0)) := by rw [slot_self]; exact hGx.hasFDerivAt
      have h2 := (h1.comp_hasDerivAt (x 0) (slot_hasDerivAt x (x 0))).unique (hGd x hx)
      simpa [jac, pd, F, slot] using h2
    have h1 : ∀ i : Fin 4, i ≠ 0 → ∀ a, jac F x i a = if i = a then 1 else 0 := by
      intro i hi a
      have : (fun z => F z i) = fun z : Pt => z i := by funext z; simp [F, slot, hi]
      have h3 : HasFDerivAt (fun z : Pt => z i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
      simp only [jac, Matrix.of_apply, pd, this, h3.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
    have ht : (jac F x).BlockTriangular id := by
      intro i j hij
      have hi : i ≠ 0 := fun h => by subst h; exact absurd hij (by simp)
      rw [h1 i hi j, ite_eq_right (show i ≠ j from fun h => by subst h; exact lt_irrefl _ hij)]
    rw [Matrix.det_of_isUpperTriangular ht, Fin.prod_univ_four, h0, h1 1 (by decide) 1, h1 2 (by decide) 2,
      h1 3 (by decide) 3]
    simp
  -- F is injective on the box
  have hinj : InjOn F (univ.pi I) := by
    intro x hx z hz hxz
    have hr : ∀ i : Fin 4, i ≠ 0 → x i = z i := fun i hi => by
      have := congrFun hxz i; simpa [F, slot, hi] using this
    have hG' : G x = G z := by have := congrFun hxz 0; simpa [F, slot] using this
    have hz' : z = slot x (z 0) := by
      funext i; by_cases h : i = 0
      · subst h; simp [slot]
      · simp [slot, h, hr i h]
    have hm : StrictMonoOn (fun s => G (slot x s)) (I 0) := by
      have hd : ∀ s ∈ I 0, HasDerivAt (fun s => G (slot x s)) (ρ (slot x s)) s := fun s hs => by
        have := hGd _ (slot_mem hx hs)
        simpa [slot_slot, slot_zero] using this
      refine strictMonoOn_of_deriv_pos (hC 0).convex (fun s hs => (hd s hs).continuousAt.continuousWithinAt) ?_
      intro s hs
      have hs' := interior_subset hs
      rw [(hd s hs').deriv]; exact hpos _ (slot_mem hx hs')
    have h0 : x 0 = z 0 := by
      refine hm.injOn (hx 0 trivial) (hz 0 trivial) ?_
      rw [slot_self, ← hz', hG']
    funext i; by_cases h : i = 0
    · subst h; exact h0
    · exact hr i h
  -- the derivative of F as an equivalence
  have heq : ∀ x ∈ univ.pi I, ∃ L : Pt ≃L[ℝ] Pt, HasFDerivAt F (L : Pt →L[ℝ] Pt) x := by
    intro x hx
    have hu : IsUnit (LinearMap.det (fderiv ℝ F x : Pt →ₗ[ℝ] Pt)) := by
      rw [← LinearMap.det_toMatrix', ← jac_eq_toMatrix (hdF x hx), hjF x hx]
      exact isUnit_iff_ne_zero.2 (hpos x hx).ne'
    refine ⟨(LinearEquiv.ofIsUnitDet (f := (fderiv ℝ F x : Pt →ₗ[ℝ] Pt)) (v := Pi.basisFun ℝ (Fin 4))
      (v' := Pi.basisFun ℝ (Fin 4)) (by simpa using hu)).toContinuousLinearEquiv, ?_⟩
    have h := (hdF x hx).hasFDerivAt
    exact h
  set φ : Pt → Pt := Function.invFunOn F (univ.pi I) with hφdef
  have hinv : ∀ x ∈ univ.pi I, φ (F x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  -- F is open on the box, and φ is a local inverse of the class of F
  have hloc : ∀ x ∈ univ.pi I, F '' (univ.pi I) ∈ 𝓝 (F x) ∧ ContDiffAt ℝ n φ (F x) := by
    intro x hx
    obtain ⟨L, hL⟩ := heq x hx
    have hst := (hF x hx).hasStrictFDerivAt hL hn0
    have hmap := hst.map_nhds_eq_of_equiv
    refine ⟨by rw [← hmap]; exact image_mem_map (hB.mem_nhds hx), ?_⟩
    have hc1 := (hF x hx).to_localInverse hL hn0
    refine hc1.congr_of_eventuallyEq ?_
    rw [← hmap]
    have hleft := hst.eventually_left_inverse
    refine Filter.eventually_map.2 ?_
    filter_upwards [hleft, hB.mem_nhds hx] with z h1 h2
    rw [hinv z h2]; exact h1.symm
  have hid : ∀ x ∈ univ.pi I, (fderiv ℝ φ (F x)).comp (fderiv ℝ F x) = ContinuousLinearMap.id ℝ Pt := by
    intro x hx
    have h1 := ((hloc x hx).2.differentiableAt hn0).hasFDerivAt.comp x (hdF x hx).hasFDerivAt
    have h2 : HasFDerivAt (φ ∘ F) (ContinuousLinearMap.id ℝ Pt) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq (by
        filter_upwards [hB.mem_nhds hx] with z hz using hinv z hz)
    exact h1.unique h2
  refine ⟨F '' univ.pi I, φ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩; exact (hloc x hx).1
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; rw [hinv x hx]; exact hx
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ h
      rw [hinv x hx, hinv z hz] at h; rw [h]
    · intro x hx; exact ⟨F x, ⟨x, hx, rfl⟩, hinv x hx⟩
  · rintro a _ ⟨x, hx, rfl⟩
    exact (contDiffAt_pi.1 (hloc x hx).2 a).contDiffWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    have hdφ : DifferentiableAt ℝ φ (F x) := (hloc x hx).2.differentiableAt hn0
    have hmul : (jac φ (F x)).det * (jac F x).det = 1 := by
      rw [← Matrix.det_mul, jac_eq_toMatrix hdφ, jac_eq_toMatrix (hdF x hx), ← LinearMap.toMatrix'_comp,
        ← ContinuousLinearMap.toLinearMap_comp, hid x hx]
      simp
    rw [hinv x hx, ← hjF x hx]
    exact eq_inv_of_mul_eq_one_left hmul
  · intro h2n hρ0
    have h2 : (2 : WithTop ℕ∞) ≤ n :=
      show ((2 : ℕ∞) : WithTop ℕ∞) ≤ n from WithTop.coe_le_coe.2 h2n
    have hGc : ContDiffAt ℝ 2 G c := (hG.contDiffAt (hB.mem_nhds hc)).of_le h2
    -- the second derivatives of G vanish at c
    have hG1 : ∀ x ∈ univ.pi I, pd G 0 x = ρ x := by
      intro x hx
      have h1 : HasFDerivAt G (fderiv ℝ G x) (slot x (x 0)) := by
        rw [slot_self]; exact ((hG.contDiffAt (hB.mem_nhds hx)).differentiableAt hn0).hasFDerivAt
      exact (h1.comp_hasDerivAt (x 0) (slot_hasDerivAt x (x 0))).unique (hGd x hx)
    have hG0b : ∀ b, pd2 G 0 b c = 0 := fun b => by
      rw [pd2, pd_eq_of_eventuallyEq (h := ρ) (by filter_upwards [hB.mem_nhds hc] with x hx using hG1 x hx), hρ0]
    have hline : ∀ {f : Pt → ℝ} {a : Fin 4} {x : Pt}, a ≠ 0 → x 0 = c 0 → (∀ z : Pt, z 0 = c 0 → f z = 0) →
        DifferentiableAt ℝ f x → pd f a x = 0 := by
      intro f a x ha hx hf hfd
      have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single a 1 : Pt)) (Pi.single a 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a 1 : Pt)).const_add x
      have h1 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (Pi.single a 1 : Pt)) := by simpa using hfd.hasFDerivAt
      refine (h1.comp_hasDerivAt (0 : ℝ) hl).unique ?_
      have : (f ∘ fun t : ℝ => x + t • (Pi.single a 1 : Pt)) = fun _ => 0 := by
        funext t; exact hf _ (by simp [hx, ha.symm])
      rw [this]; exact hasDerivAt_const _ _
    have hG2 : ∀ a b, pd2 G a b c = 0 := by
      intro a b
      by_cases ha : a = 0
      · subst ha; exact hG0b b
      by_cases hb : b = 0
      · subst hb; rw [pd2_comm hGc]; exact hG0b a
      have hsl : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ G z := by
        filter_upwards [hB.mem_nhds hc] with x hx using (hG.contDiffAt (hB.mem_nhds hx)).differentiableAt hn0
      have hl : HasDerivAt (fun t : ℝ => c + t • (Pi.single b 1 : Pt)) (Pi.single b 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single b 1 : Pt)).const_add c
      have h1 : HasFDerivAt (pd G a) (fderiv ℝ (pd G a) c) (c + (0 : ℝ) • (Pi.single b 1 : Pt)) := by
        simpa using (differentiableAt_pd hGc a).hasFDerivAt
      refine (h1.comp_hasDerivAt (0 : ℝ) hl).unique ?_
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      have hct : Tendsto (fun t : ℝ => c + t • (Pi.single b 1 : Pt)) (𝓝 0) (𝓝 c) := by
        have := hl.continuousAt.tendsto; simpa using this
      filter_upwards [hct.eventually hsl] with t ht
      exact hline ha (by simp [Ne.symm hb]) hG0 ht
    -- so the derivative of DF vanishes at c, and that of Dφ at F c
    have hF2 : ContDiffAt ℝ 2 F c := (hF c hc).of_le h2
    have hφ2 : ContDiffAt ℝ 2 φ (F c) := (hloc c hc).2.of_le h2
    have hFpd : ∀ μ a b, pd2 (fun z => F z μ) a b c = 0 := by
      intro μ a b
      by_cases hμ : μ = 0
      · subst hμ
        have : (fun z => F z 0) = G := by funext z; simp [F, slot]
        rw [this]; exact hG2 a b
      · have e : pd (fun z => F z μ) a = fun _ => if μ = a then 1 else 0 := by
          have : (fun z => F z μ) = fun z : Pt => z μ := by funext z; simp [F, slot, hμ]
          funext z
          have h3 : HasFDerivAt (fun z : Pt => z μ) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ) z :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).hasFDerivAt
          rw [this, pd, h3.fderiv]
          simp [Pi.single_apply]
        rw [pd2, e, pd_const]
    refine ⟨F c, ⟨c, hc, rfl⟩, hinv c hc, ?_⟩
    have hJF : ∀ μ a, HasFDerivAt (fun x => jac F x μ a) (0 : Pt →L[ℝ] ℝ) c := fun μ a => by
      have hd := (differentiableAt_pd (contDiffAt_pi.1 hF2 μ) a).hasFDerivAt
      have h0 : fderiv ℝ (pd (fun z => F z μ) a) c = 0 := by
        ext v
        have hv : v = ∑ j : Fin 4, v j • (Pi.single j 1 : Pt) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum]
        exact Finset.sum_eq_zero fun j _ => by
          have := hFpd μ a j; rw [pd2, pd] at this; rw [map_smul, this, smul_zero]
      rwa [h0] at hd
    have hprod : ∀ x ∈ univ.pi I, jac φ (F x) * jac F x = 1 := fun x hx => by
      rw [jac_eq_toMatrix ((hloc x hx).2.differentiableAt hn0), jac_eq_toMatrix (hdF x hx), ← LinearMap.toMatrix'_comp,
        ← ContinuousLinearMap.toLinearMap_comp, hid x hx]
      simp
    intro μ a b
    -- D²φ(F c)(DF c u) = 0 for every u
    have hJφ : ∀ k, DifferentiableAt ℝ (fun w => jac φ w μ k) (F c) := fun k =>
      differentiableAt_pd (contDiffAt_pi.1 hφ2 μ) k
    have hcomp : ∀ k, HasFDerivAt (fun x => jac φ (F x) μ k)
        ((fderiv ℝ (fun w => jac φ w μ k) (F c)).comp (fderiv ℝ F c)) c := fun k =>
      (hJφ k).hasFDerivAt.comp c (hdF c hc).hasFDerivAt
    have hzero : ∀ l, ∑ k, jac F c k l • ((fderiv ℝ (fun w => jac φ w μ k) (F c)).comp (fderiv ℝ F c)) = 0 := by
      intro l
      have h1 := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hcomp k).fun_mul (hJF k l)
      have h3 : HasFDerivAt (fun x => ∑ k, jac φ (F x) μ k * jac F x k l) (0 : Pt →L[ℝ] ℝ) c :=
        (hasFDerivAt_const ((1 : Matrix (Fin 4) (Fin 4) ℝ) μ l) c).congr_of_eventuallyEq (by
          filter_upwards [hB.mem_nhds hc] with x hx
          rw [← Matrix.mul_apply, hprod x hx])
      simpa using h1.unique h3
    have hprod' : jac F c * jac φ (F c) = 1 := mul_eq_one_comm.1 (hprod c hc)
    have hall : ∀ k, (fderiv ℝ (fun w => jac φ w μ k) (F c)).comp (fderiv ℝ F c) = 0 := by
      intro k
      have h1 : ∑ l, jac φ (F c) l k • ∑ j, jac F c j l •
          ((fderiv ℝ (fun w => jac φ w μ j) (F c)).comp (fderiv ℝ F c)) = 0 := by simp only [hzero, smul_zero,
            Finset.sum_const_zero]
      simp only [Finset.smul_sum, smul_smul] at h1
      rw [Finset.sum_comm] at h1
      simp only [← Finset.sum_smul] at h1
      have h4 : ∀ j, ∑ l, jac φ (F c) l k * jac F c j l = if j = k then 1 else 0 := fun j => by
        have := congrFun (congrFun hprod' j) k
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      simpa [h4] using h1
    obtain ⟨L, hL⟩ := heq c hc
    have h5 := congrArg (fun T : Pt →L[ℝ] ℝ => T (L.symm (Pi.single b 1))) (hall a)
    have h6 : fderiv ℝ F c (L.symm (Pi.single b 1)) = Pi.single b 1 := by
      rw [hL.fderiv]; exact L.apply_symm_apply _
    simp only [ContinuousLinearMap.comp_apply, h6] at h5
    exact h5

theorem exists_coords {I : Fin 4 → Set ℝ} (hI : ∀ i, IsOpen (I i)) (hC : ∀ i, (I i).OrdConnected)
    {ρ : Pt → ℝ} {n : ℕ∞} (hn : 1 ≤ n) (hρ : ContDiffOn ℝ n ρ (univ.pi I)) (hpos : ∀ x ∈ univ.pi I, 0 < ρ x) :
    ∃ (V : Set Pt) (φ : Pt → Pt), IsOpen V ∧ BijOn φ V (univ.pi I) ∧ (∀ a, ContDiffOn ℝ n (fun z => φ z a) V) ∧
      ∀ y ∈ V, (jac φ y).det = (ρ (φ y))⁻¹ := by
  rcases (univ.pi I).eq_empty_or_nonempty with he | ⟨c, hc⟩
  · rw [he]
    exact ⟨∅, id, isOpen_empty, bijOn_empty _, fun a => contDiffOn_empty, fun y hy => hy.elim⟩
  obtain ⟨V, φ, h1, h2, h3, h4, _⟩ := exists_coords_at hI hC hn hρ hpos hc
  exact ⟨V, φ, h1, h2, h3, h4⟩

theorem lgs_C2 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} {n : WithTop ℕ∞}
    (hg : ∀ a b, ContDiffAt ℝ n (fun y => g y a b) x) (hd : (g x).det < 0) : ContDiffAt ℝ n (lgs g) x := by
  have hdet : ContDiffAt ℝ n (fun y => (g y).det) x := by
    simp only [Matrix.det_apply]
    exact ContDiffAt.sum fun σ _ => (contDiffAt_prod fun i _ => hg _ _).const_smul _
  have hpos : 0 < -(g x).det := neg_pos.2 hd
  exact (hdet.neg.sqrt hpos.ne').log (Real.sqrt_pos.2 hpos).ne'

/-- Where the first and second derivatives of lg √−g vanish, S_im = 0 and G_im is the left side of (6). -/
theorem jet_core {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U)
    (hg : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hd : ∀ y ∈ U, (g y).det < 0) {x : Pt} (hx : x ∈ U) (h1 : ∀ a, pd (lgs g) a x = 0)
    (h2 : ∀ a b, pd2 (lgs g) a b x = 0) (i m : Fin 4) : S13b g i m x = 0 ∧ ricci g i m x = L16a g i m x := by
  have hS : S13b g i m x = 0 := by
    rw [S13b_eq_cov hU hg hs hd hx]
    simp only [EinsteinFormal.Core.covDerivCovec, h1, mul_zero, Finset.sum_const_zero, sub_zero]
    exact h2 i m
  have hne : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hd y hy).ne
  refine ⟨hS, ?_⟩
  rw [(eq12_13 U g hU hg hs hne x hx i m).1, (eq12_13 U g hU hg hs hne x hx i m).2, hS, add_zero]
  exact eq16a U g hU hg hs hne x hx i m

/-- The first two derivatives of lg √−g vanish at x with those of det g. -/
theorem lgs_jet_of_det {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt}
    (hg : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x) (hd : (g x).det < 0)
    (h1 : ∀ a, pd (fun y => (g y).det) a x = 0) (h2 : ∀ a b, pd2 (fun y => (g y).det) a b x = 0) :
    (∀ a, pd (lgs g) a x = 0) ∧ ∀ a b, pd2 (lgs g) a b x = 0 := by
  have hdet : ContDiffAt ℝ 2 (fun y => (g y).det) x := by
    simp only [Matrix.det_apply]
    exact ContDiffAt.sum fun σ _ => (contDiffAt_prod fun i _ => hg _ _).const_smul _
  have hev : ∀ᶠ y in 𝓝 x, (g y).det < 0 ∧ DifferentiableAt ℝ (fun y => (g y).det) y := by
    refine (hdet.continuousAt.eventually_lt continuousAt_const hd).and ?_
    filter_upwards [hdet.eventually (by simp)] with y hy using hy.differentiableAt (by norm_num)
  have hform : ∀ a, pd (lgs g) a =ᶠ[𝓝 x] fun y => (1 / 2 * ((g y).det)⁻¹) * pd (fun y => (g y).det) a y := by
    intro a
    filter_upwards [hev.eventually_nhds] with y hy
    have hy0 := hy.self_of_nhds
    have e : lgs g =ᶠ[𝓝 y] fun z => 1 / 2 * Real.log ((g z).det) := by
      filter_upwards [hy] with z hz
      rw [lgs, Real.log_sqrt (by linarith [hz.1]), Real.log_neg_eq_log]; ring
    rw [pd_eq_of_eventuallyEq e a, pd_const_mul (hy0.2.log hy0.1.ne), pd_log hy0.2 hy0.1.ne]
    ring
  refine ⟨fun a => by rw [(hform a).self_of_nhds]; simp only [h1 a, mul_zero], fun a b => ?_⟩
  have hdd := differentiableAt_pd hdet a
  have hdi : DifferentiableAt ℝ (fun y => 1 / 2 * ((g y).det)⁻¹) x :=
    ((hdet.differentiableAt (by norm_num)).fun_inv hd.ne).const_mul _
  rw [pd2, pd_eq_of_eventuallyEq (hform a) b, pd_mul hdi hdd, h1 a]
  have := h2 a b
  rw [pd2] at this
  rw [this]; ring

/-- The chain rule for the first two derivatives where those of the outer function vanish. -/
theorem jet_comp {h : Pt → ℝ} {φ : Pt → Pt} {y : Pt} (hh : ContDiffAt ℝ 2 h (φ y)) (hφ : ContDiffAt ℝ 2 φ y)
    (h1 : ∀ a, pd h a (φ y) = 0) (h2 : ∀ a b, pd2 h a b (φ y) = 0) :
    (∀ a, pd (fun z => h (φ z)) a y = 0) ∧ ∀ a b, pd2 (fun z => h (φ z)) a b y = 0 := by
  have hz : ∀ {f : Pt → ℝ} {w : Pt}, (∀ a, pd f a w = 0) → fderiv ℝ f w = 0 := by
    intro f w hf
    ext v
    have hv : v = ∑ j : Fin 4, v j • (Pi.single j 1 : Pt) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul]
    exact Finset.sum_eq_zero fun j _ => by
      have := hf j; rw [pd] at this; rw [this, smul_zero]
  have hD : ContDiffAt ℝ 1 (fderiv ℝ h) (φ y) := hh.fderiv_right (by norm_num)
  have hDD : fderiv ℝ (fderiv ℝ h) (φ y) = 0 := by
    ext u v
    have hv : v = ∑ j : Fin 4, v j • (Pi.single j 1 : Pt) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
    have key : ∀ j, fderiv ℝ (fderiv ℝ h) (φ y) u (Pi.single j 1) = 0 := by
      intro j
      have e : fderiv ℝ (pd h j) (φ y) = 0 := hz fun b => h2 j b
      have e2 : HasFDerivAt (pd h j) _ (φ y) :=
        (hD.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ) : Pt) (φ y))
      rw [e2.fderiv] at e
      have := congrArg (fun L : Pt →L[ℝ] ℝ => L u) e
      simpa using this
    rw [hv, map_sum]
    simp only [map_smul, key, smul_zero, Finset.sum_const_zero]
    simp
  have hD0 : fderiv ℝ h (φ y) = 0 := hz h1
  have hφd := hφ.differentiableAt (by norm_num)
  have hev : ∀ᶠ z in 𝓝 y, fderiv ℝ (fun w => h (φ w)) z = (fderiv ℝ h (φ z)).comp (fderiv ℝ φ z) := by
    filter_upwards [hφ.eventually (by simp), hφ.continuousAt.eventually (hh.eventually (by simp))] with z hz1 hz2
    exact fderiv_comp z (hz2.differentiableAt (by norm_num)) (hz1.differentiableAt (by norm_num))
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · rw [pd, hev.self_of_nhds, hD0]; simp
  · have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) y := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hDh : HasFDerivAt (fun z => fderiv ℝ h (φ z)) (0 : Pt →L[ℝ] Pt →L[ℝ] ℝ) y := by
      have := (hD.differentiableAt (by norm_num)).hasFDerivAt.comp y hφd.hasFDerivAt
      rw [hDD, ContinuousLinearMap.zero_comp] at this
      exact this
    have hc := (hDh.clm_comp hDφ.hasFDerivAt).clm_apply (hasFDerivAt_const (Pi.single a (1 : ℝ) : Pt) y)
    have e : pd (fun z => h (φ z)) a =ᶠ[𝓝 y] fun z => (fderiv ℝ h (φ z)).comp (fderiv ℝ φ z) (Pi.single a 1) := by
      filter_upwards [hev] with z hz using by rw [pd, hz]
    rw [pd2, pd_eq_of_eventuallyEq e b, pd, hc.fderiv, hD0]
    simp

/-- The quadratic Taylor polynomial of f at p. -/
noncomputable def tay (f : Pt → ℝ) (p x : Pt) : ℝ :=
  f p + ∑ a, pd f a p * (x a - p a) + 1 / 2 * ∑ a, ∑ b, pd2 f a b p * ((x a - p a) * (x b - p b))

theorem tay_contDiff (f : Pt → ℝ) (p : Pt) {n : WithTop ℕ∞} : ContDiff ℝ n (tay f p) := by
  have hc : ∀ a : Fin 4, ContDiff ℝ n (fun x : Pt => x a - p a) := fun a =>
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) a).sub contDiff_const
  unfold tay
  exact (contDiff_const.add (ContDiff.sum fun a _ => contDiff_const.mul (hc a))).add
    (contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun b _ => contDiff_const.mul ((hc a).mul (hc b))))

theorem pd_coord (p : Pt) (a c : Fin 4) (x : Pt) : pd (fun x : Pt => x a - p a) c x = if a = c then 1 else 0 := by
  have h : HasFDerivAt (fun x : Pt => x a - p a) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).hasFDerivAt.sub_const _
  simp [pd, h.fderiv, Pi.single_apply]

theorem tay_jet {f : Pt → ℝ} {p : Pt} (hf : ContDiffAt ℝ 2 f p) :
    tay f p p = f p ∧ (∀ c, pd (tay f p) c p = pd f c p) ∧ ∀ c d, pd2 (tay f p) c d p = pd2 f c d p := by
  have hd : ∀ (a : Fin 4) (x : Pt), DifferentiableAt ℝ (fun x : Pt => x a - p a) x := fun a x => by fun_prop
  have hfirst : ∀ c, pd (tay f p) c = fun x => pd f c p + ∑ b, pd2 f c b p * (x b - p b) := by
    intro c; funext x
    have h1 : ∀ a, pd (fun x : Pt => pd f a p * (x a - p a)) c x = pd f a p * if a = c then 1 else 0 := fun a => by
      rw [pd_const_mul (hd a x), pd_coord]
    have h2 : ∀ a b, pd (fun x : Pt => pd2 f a b p * ((x a - p a) * (x b - p b))) c x =
        pd2 f a b p * ((if a = c then 1 else 0) * (x b - p b) + (x a - p a) * if b = c then 1 else 0) := fun a b => by
      rw [pd_const_mul ((hd a x).fun_mul (hd b x)), pd_mul (hd a x) (hd b x), pd_coord, pd_coord]; ring
    have d2 : ∀ a b, DifferentiableAt ℝ (fun x : Pt => pd2 f a b p * ((x a - p a) * (x b - p b))) x := fun a b => by fun_prop
    have e : pd (tay f p) c x = ∑ a, pd f a p * (if a = c then 1 else 0) + 1 / 2 * ∑ a, ∑ b, pd2 f a b p *
        ((if a = c then 1 else 0) * (x b - p b) + (x a - p a) * if b = c then 1 else 0) := by
      unfold tay
      rw [pd_add (by fun_prop) (by fun_prop), pd_add (by fun_prop) (by fun_prop), pd_const, zero_add,
        pd_sum (fun a => by fun_prop), pd_const_mul (by fun_prop), pd_sum (fun a => by fun_prop)]
      simp only [h1]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pd_sum (fun b => d2 a b)]
      exact Finset.sum_congr rfl fun b _ => h2 a b
    rw [e]
    have hsym : ∀ a, pd2 f a c p = pd2 f c a p := fun a => pd2_comm hf a c
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, hsym]
    ring
  refine ⟨by simp [tay], fun c => by rw [hfirst]; simp, fun c d => ?_⟩
  rw [pd2, hfirst, pd_add (by fun_prop) (by fun_prop), pd_const, zero_add, pd_sum (fun a => by fun_prop)]
  have : ∀ b, pd (fun x : Pt => pd2 f c b p * (x b - p b)) d p = pd2 f c b p * if b = d then 1 else 0 := fun b => by
    rw [pd_const_mul (hd b p), pd_coord]
  simp only [this]; simp

theorem det_gpull_eq {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ : Pt → Pt} {ρ : Pt → ℝ} {y : Pt}
    (h : (jac φ y).det = (ρ (φ y))⁻¹) : (gpull g φ y).det = (ρ (φ y))⁻¹ ^ 2 * (g (φ y)).det := by
  rw [(eqDet1 g φ y).1, h]

theorem gpull_symm {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ : Pt → Pt} {y : Pt}
    (hs : ∀ μ ν, g (φ y) μ ν = g (φ y) ν μ) (μ ν : Fin 4) : gpull g φ y μ ν = gpull g φ y ν μ := by
  have hT : (g (φ y)).transpose = g (φ y) := by ext a b; exact hs b a
  have : (gpull g φ y).transpose = gpull g φ y := by
    simp only [gpull, Matrix.transpose_mul, Matrix.transpose_transpose, hT, Matrix.mul_assoc]
  exact (congrFun (congrFun this ν) μ)

theorem coord801 : Coord801 := by
  intro I g hI hC hg _ hd
  have hB : IsOpen (univ.pi I) := isOpen_set_pi finite_univ fun i _ => hI i
  have hρ : ContDiffOn ℝ (3 : ℕ∞) (fun x => Real.exp (lgs g x)) (univ.pi I) := fun x hx =>
    (lgs_C2 (n := (3 : ℕ∞)) (fun a b => (hg a b).contDiffAt (hB.mem_nhds hx)) (hd x hx)).exp.contDiffWithinAt
  obtain ⟨V, φ, hV, hbij, hφ, hj⟩ := exists_coords hI hC (by norm_num) hρ fun x _ => Real.exp_pos _
  refine ⟨V, φ, hV, hbij, hφ, fun y hy => by rw [hj y hy]; exact (inv_pos.2 (Real.exp_pos _)).ne', ?_, ?_⟩
  · intro μ ν y hy
    exact (gpull_C2 (fun a => (hφ a).contDiffAt (hV.mem_nhds hy))
      (fun a b => ((hg a b).contDiffAt (hB.mem_nhds (hbij.mapsTo hy))).of_le (by norm_num)) μ ν).contDiffWithinAt
  · intro y hy
    have hneg := hd _ (hbij.mapsTo hy)
    have hpos : 0 < -(g (φ y)).det := neg_pos.2 hneg
    rw [det_gpull_eq (ρ := fun x => Real.exp (lgs g x)) (hj y hy), lgs, Real.exp_log (Real.sqrt_pos.2 hpos), inv_pow,
      Real.sq_sqrt hpos.le, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]

/-- Around a point of an open set there is a product of open intervals inside it. -/
theorem exists_box {U : Set Pt} (hU : IsOpen U) {x : Pt} (hx : x ∈ U) :
    ∃ I : Fin 4 → Set ℝ, (∀ i, IsOpen (I i)) ∧ (∀ i, (I i).OrdConnected) ∧ x ∈ univ.pi I ∧ univ.pi I ⊆ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨fun i => Metric.ball (x i) ε, fun i => Metric.isOpen_ball, fun i => ?_, fun i _ => Metric.mem_ball_self hε, ?_⟩
  · simp only [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  · rw [← ball_pi x hε]; exact hb

theorem coord845 : Coord845 := by
  intro U g hU hg hs hd x hx
  obtain ⟨I, hI, hC, hxI, hIU⟩ := exists_box hU hx
  obtain ⟨V, φ, hV, hbij, hφ, hj, hg', h1⟩ := coord801 I g hI hC (fun μ ν => (hg μ ν).mono hIU)
    (fun y hy => hs y (hIU hy)) fun y hy => hd y (hIU hy)
  obtain ⟨y₀, hy₀, hφy⟩ := hbij.surjOn hxI
  have hm : MapsTo φ V U := fun y hy => hIU (hbij.mapsTo hy)
  refine ⟨V, φ, y₀, hV, hy₀, hφy, hm, hbij.injOn, hφ, hj, hg', h1, fun κ T T' y hy hT => ?_⟩
  rw [(cov845 U V g φ hU hV hm hφ hj (fun μ ν => (hg μ ν).of_le (by norm_num)) hs (fun y hy => (hd y hy).ne) κ T T'
    y hy hT).2.2]
  exact eq2a_6 V (gpull g φ) hV hg' (fun y hy => gpull_symm (hs _ (hm hy))) h1 κ T' y hy

theorem eq2a_6_jet : Eq2a_6_jet := by
  intro U g hU hg hs hd x hx h1 h2
  obtain ⟨k1, k2⟩ := lgs_jet_of_det (fun a b => (hg a b).contDiffAt (hU.mem_nhds hx)) (hd x hx) h1 h2
  have h := jet_core hU hg hs hd hx k1 k2
  exact ⟨fun i m => (h i m).1, fun i m => (h i m).2, fun κ T => by simp only [fun i m => (h i m).2]⟩

/-- The first and second derivatives of −e^{2h} vanish where those of h do. -/
theorem neg_exp_jet {h : Pt → ℝ} {x : Pt} (hh : ContDiffAt ℝ 2 h x) (h1 : ∀ a, pd h a x = 0)
    (h2 : ∀ a b, pd2 h a b x = 0) :
    (∀ a, pd (fun z => -Real.exp (2 * h z)) a x = 0) ∧ ∀ a b, pd2 (fun z => -Real.exp (2 * h z)) a b x = 0 := by
  have hform : ∀ a, pd (fun z => -Real.exp (2 * h z)) a =ᶠ[𝓝 x] fun z => -(2 * Real.exp (2 * h z)) * pd h a z := by
    intro a
    filter_upwards [hh.eventually (by simp)] with z hz
    have hd := (hz.differentiableAt (by norm_num)).hasFDerivAt
    have := ((hd.const_mul 2).exp).fun_neg
    rw [pd, this.fderiv, pd]
    simp; ring
  refine ⟨fun a => by rw [(hform a).self_of_nhds]; simp only [h1 a, mul_zero], fun a b => ?_⟩
  have hd := hh.differentiableAt (by norm_num)
  rw [pd2, pd_eq_of_eventuallyEq (hform a) b, pd_mul (by fun_prop) (differentiableAt_pd hh a), h1 a]
  have := h2 a b
  rw [pd2] at this
  rw [this]; ring

theorem coordPoint : CoordPoint := by
  intro U g hU hg hs hd x hx
  have hgx : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x := fun a b => (hg a b).contDiffAt (hU.mem_nhds hx)
  have hl : ContDiffAt ℝ 2 (lgs g) x := lgs_C2 hgx (hd x hx)
  set q : Pt → ℝ := tay (lgs g) x with hq
  obtain ⟨t0, t1, t2⟩ := tay_jet hl
  obtain ⟨W, φ, hW, hbij, hφ, hj⟩ := exists_coords (I := fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => ordConnected_univ) (n := ⊤) le_top (ρ := fun z => Real.exp (q z))
    (tay_contDiff (lgs g) x).exp.contDiffOn fun z _ => Real.exp_pos _
  obtain ⟨y₀, hy₀, hφy⟩ := hbij.surjOn (show x ∈ univ.pi fun _ : Fin 4 => (univ : Set ℝ) by simp)
  have hφc : ContinuousOn φ W := continuousOn_pi.2 fun a => (hφ a).continuousOn
  set V : Set Pt := W ∩ φ ⁻¹' U with hVdef
  have hV : IsOpen V := hφc.isOpen_inter_preimage hW hU
  have hy : y₀ ∈ V := ⟨hy₀, by change φ y₀ ∈ U; rw [hφy]; exact hx⟩
  have hm : MapsTo φ V U := fun y hy => hy.2
  have hφV : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => φ z a) V := fun a => (hφ a).mono inter_subset_left
  have hφ3 : ∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V := fun a => (hφV a).of_le (show ((3 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
  have hjV : ∀ y ∈ V, (jac φ y).det ≠ 0 := fun y hy => by
    rw [hj y hy.1]; exact (inv_pos.2 (Real.exp_pos _)).ne'
  -- det g' = −e^{2h} ∘ φ with h = lg √−g − q
  set h : Pt → ℝ := fun z => lgs g z - q z with hh
  have hdet : ∀ y ∈ V, (gpull g φ y).det = -Real.exp (2 * h (φ y)) := by
    intro y hy
    have hpos : 0 < -(g (φ y)).det := neg_pos.2 (hd _ hy.2)
    have e : Real.exp (2 * lgs g (φ y)) = -(g (φ y)).det := by
      rw [two_mul, Real.exp_add, lgs, Real.exp_log (Real.sqrt_pos.2 hpos), Real.mul_self_sqrt hpos.le]
    have e2 : Real.exp (2 * h (φ y)) = Real.exp (2 * lgs g (φ y)) * (Real.exp (q (φ y)))⁻¹ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; simp only [hh]; push_cast; ring
    rw [det_gpull_eq (ρ := fun z => Real.exp (q z)) (hj y hy.1), e2, e]; ring
  have hqC : ContDiff ℝ 2 q := tay_contDiff (lgs g) x
  have hhC : ContDiffAt ℝ 2 h x := hl.sub hqC.contDiffAt
  have h0 : h x = 0 := by simp only [hh, hq, t0, sub_self]
  have h1 : ∀ a, pd h a x = 0 := fun a => by
    rw [hh, pd_sub (hl.differentiableAt (by norm_num)) (hqC.contDiffAt.differentiableAt (by norm_num)), hq, t1, sub_self]
  have h2 : ∀ a b, pd2 h a b x = 0 := fun a b => by
    have e : pd h a =ᶠ[𝓝 x] fun z => pd (lgs g) a z - pd q a z := by
      filter_upwards [hl.eventually (by simp)] with z hz
      exact pd_sub (hz.differentiableAt (by norm_num)) (hqC.contDiffAt.differentiableAt (by norm_num)) a
    rw [pd2, pd_eq_of_eventuallyEq e b, pd_sub (differentiableAt_pd hl a) (differentiableAt_pd hqC.contDiffAt a)]
    exact sub_eq_zero.2 (t2 a b).symm
  obtain ⟨n1, n2⟩ := neg_exp_jet hhC h1 h2
  have hφ2 : ContDiffAt ℝ 2 φ y₀ :=
    contDiffAt_pi.2 fun a => ((hφ3 a).contDiffAt (hV.mem_nhds hy)).of_le (by norm_num)
  have hEC : ContDiffAt ℝ 2 (fun z => -Real.exp (2 * h z)) x := (contDiffAt_const.mul hhC).exp.neg
  obtain ⟨c1, c2⟩ := jet_comp (h := fun z => -Real.exp (2 * h z)) (φ := φ) (y := y₀)
    (by rw [hφy]; exact hEC) hφ2 (by rw [hφy]; exact n1) (by rw [hφy]; exact n2)
  have hev : (fun y => (gpull g φ y).det) =ᶠ[𝓝 y₀] fun y => -Real.exp (2 * h (φ y)) :=
    eventually_of_mem (hV.mem_nhds hy) hdet
  have d1 : ∀ a, pd (fun y => (gpull g φ y).det) a y₀ = 0 := fun a => by
    rw [pd_eq_of_eventuallyEq hev a]; exact c1 a
  have d2 : ∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0 := fun a b => by
    have e : pd (fun y => (gpull g φ y).det) a =ᶠ[𝓝 y₀] pd (fun y => -Real.exp (2 * h (φ y))) a := by
      filter_upwards [hev.eventually_nhds] with z hz using pd_eq_of_eventuallyEq hz a
    rw [pd2, pd_eq_of_eventuallyEq e b]; exact c2 a b
  refine ⟨V, φ, y₀, hV, hy, hφy, hm, hbij.injOn.mono inter_subset_left, hφV, hjV, ?_, d1, d2, fun κ T T' hT => ?_⟩
  · rw [hdet y₀ hy, hφy, h0]; simp
  have hc := (cov845 U V g φ hU hV hm hφ3 hjV hg hs (fun y hy => (hd y hy).ne) κ T T' y₀ hy (by rw [hφy]; exact hT)).2.2
  rw [hφy] at hc
  rw [hc]
  refine (eq2a_6_jet V (gpull g φ) hV ?_ (fun y hy => gpull_symm (hs _ (hm hy))) ?_ y₀ hy d1 d2).2.2 κ T'
  · intro μ ν y hy
    exact (gpull_C2 (fun a => (hφ3 a).contDiffAt (hV.mem_nhds hy))
      (fun a b => (hg a b).contDiffAt (hU.mem_nhds (hm hy))) μ ν).contDiffWithinAt
  · intro y hy; rw [hdet y hy]; exact neg_neg_of_pos (Real.exp_pos _)

/-- `Eq2a_6_jet` covers fields that `Eq2a_6` does not: for g = diag(−e^{x₁³}, 1, 1, 1) the first and second derivatives of
det g vanish at 0, while det g ≠ −1 at every point with x₁ ≠ 0. -/
theorem jet_example : ∃ g : Pt → Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, ContDiff ℝ 2 fun y => g y μ ν) ∧
    (∀ y μ ν, g y μ ν = g y ν μ) ∧ (∀ y, (g y).det < 0) ∧ (∀ a, pd (fun y => (g y).det) a 0 = 0) ∧
    (∀ a b, pd2 (fun y => (g y).det) a b 0 = 0) ∧ ∀ y : Pt, y 0 ≠ 0 → (g y).det ≠ -1 := by
  have hc : ContDiff ℝ 2 fun y : Pt => y 0 := coord_contDiff 0
  have hcd : ∀ z, DifferentiableAt ℝ (fun y : Pt => y 0) z := fun z => hc.contDiffAt.differentiableAt (by norm_num)
  have hdet : ∀ y : Pt, (Matrix.diagonal ![-Real.exp (y 0 ^ 3), 1, 1, 1]).det = -Real.exp (2 * (1 / 2 * y 0 ^ 3)) := by
    intro y; rw [Matrix.det_diagonal, Fin.prod_univ_four]; simp
  have hh : ContDiff ℝ 2 fun y : Pt => 1 / 2 * y 0 ^ 3 := contDiff_const.mul (hc.pow 3)
  have hp : ∀ a, pd (fun y : Pt => 1 / 2 * y 0 ^ 3) a = fun y => 3 / 2 * y 0 ^ 2 * pd (fun y : Pt => y 0) a y := by
    intro a; funext z
    have := (((hcd z).hasFDerivAt.pow 3).const_mul (1 / 2 : ℝ)).fderiv
    rw [pd, this, pd]; simp; ring
  have hk : ∀ a z, pd (fun y : Pt => y 0) a z = if (0 : Fin 4) = a then 1 else 0 := fun a z => by
    simpa using pd_coord 0 0 a z
  obtain ⟨n1, n2⟩ := neg_exp_jet (x := 0) hh.contDiffAt (fun a => by rw [hp]; simp) (fun a b => by
    rw [pd2, hp]
    simp only [hk]
    have := ((((hcd 0).hasFDerivAt.pow 2).const_mul (3 / 2 : ℝ)).mul_const (if (0 : Fin 4) = a then (1 : ℝ) else 0)).fderiv
    rw [pd, this]; simp)
  refine ⟨fun y => Matrix.diagonal ![-Real.exp (y 0 ^ 3), 1, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [Matrix.diagonal] <;>
      first | exact contDiff_const | exact (hc.pow 3).exp.neg
  · intro y μ ν
    exact congrFun (congrFun (Matrix.diagonal_transpose _) ν) μ
  · intro y; rw [hdet]; exact neg_neg_of_pos (Real.exp_pos _)
  · simpa only [hdet] using n1
  · simpa only [hdet] using n2
  · intro y hy h
    rw [hdet, neg_inj, Real.exp_eq_one_iff] at h
    exact hy (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linarith))

end Einstein1915.Nov25
