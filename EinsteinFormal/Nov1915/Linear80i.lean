import EinsteinFormal.Nov1915.Alg80i

/-!
# Leg 80i: composition of coordinates, normal coordinates and linear substitutions

`Adm k φ V U`: φ is a one-to-one substitution of class C^k from the open V to U with det ≠ 0; compositions (`Adm.comp`) and the field in the
new coordinates (`Adm.fld`). `exists_normalM`: coordinates of the second degree in which the first derivatives of the g_μν vanish at the
point and g_μν = Mᵀ g(x) M there. `linear_change`: a linear substitution keeps the properties at the point.
-/

namespace Einstein1915.Nov25
open Einstein1915.Nov4 Einstein1915.Nov11 Einstein1916.Hamilton Filter Topology Set EinsteinCore.Jet EinsteinCore.Wave

/-! ## Composition of coordinates -/

/-- φ is a one-to-one substitution of class C^k from the open V to U with det ≠ 0. -/
def Adm (k : ℕ) (φ : Pt → Pt) (V U : Set Pt) : Prop :=
  IsOpen V ∧ MapsTo φ V U ∧ InjOn φ V ∧ (∀ a, ContDiffOn ℝ k (fun z => φ z a) V) ∧ ∀ y ∈ V, (jac φ y).det ≠ 0

theorem Adm.at {k : ℕ} {φ : Pt → Pt} {V U : Set Pt} (h : Adm k φ V U) {y : Pt} (hy : y ∈ V) (a : Fin 4) :
    ContDiffAt ℝ k (fun z => φ z a) y := (h.2.2.2.1 a).contDiffAt (h.1.mem_nhds hy)

theorem Adm.diff {k : ℕ} (hk : k ≠ 0) {φ : Pt → Pt} {V U : Set Pt} (h : Adm k φ V U) {y : Pt} (hy : y ∈ V) : DifferentiableAt ℝ φ y :=
  differentiableAt_pi.2 fun a => (h.at hy a).differentiableAt (by exact_mod_cast hk)

theorem Adm.comp {k : ℕ} (hk : k ≠ 0) {φ ψ : Pt → Pt} {V W U : Set Pt} (hφ : Adm k φ V U) (hψ : Adm k ψ W V)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) :
    Adm k (fun z => φ (ψ z)) W U ∧ ∀ z ∈ W, gpull (gpull g φ) ψ z = gpull g (fun z => φ (ψ z)) z := by
  have hc := fun z (hz : z ∈ W) => gpull_comp (g := g) (hφ.diff hk (hψ.2.1 hz)) (hψ.diff hk hz)
  exact ⟨⟨hψ.1, fun z hz => hφ.2.1 (hψ.2.1 hz), hφ.2.2.1.comp hψ.2.2.1 hψ.2.1,
    fun a => (hφ.2.2.2.1 a).comp (contDiffOn_pi.2 hψ.2.2.2.1) hψ.2.1,
    fun z hz => by rw [(hc z hz).1, Matrix.det_mul]; exact mul_ne_zero (hφ.2.2.2.2 _ (hψ.2.1 hz)) (hψ.2.2.2.2 z hz)⟩, fun z hz => (hc z hz).2⟩

theorem Adm.fld {n : ℕ} (hn : 2 ≤ n) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ : Pt → Pt} {V U : Set Pt} (hg : Fld (n : ℕ) g U)
    (h : Adm (n + 1) φ V U) : Fld (n : ℕ) (gpull g φ) V := by
  have hg2 : Fld 2 g U := ⟨hg.1, fun μ ν => (hg.2.1 μ ν).of_le (by exact_mod_cast hn), hg.2.2⟩
  have h2 := gpull_fld hg2 h.1 h.2.1 (fun a => (h.2.2.2.1 a).of_le (by exact_mod_cast (by omega : 3 ≤ n + 1))) h.2.2.2.2
  exact ⟨h.1, fun μ ν y hy => (gpull_Cn (n := (n : ℕ)) (k := (n + 1 : ℕ)) (by norm_cast) (h.at hy)
    (fun a b => (hg.2.1 a b).contDiffAt (hg.1.mem_nhds (h.2.1 hy))) μ ν).contDiffWithinAt, h2.2.2⟩

/-- A substitution of class C^k with φ(0) in U and det ≠ 0 at 0, restricted to a neighbourhood of 0. -/
theorem adm_near {k : ℕ} (hk : k ≠ 0) {φ : Pt → Pt} (hφ : ∀ a, ContDiff ℝ k fun z => φ z a) {U : Set Pt} (hU : IsOpen U) (h0 : φ 0 ∈ U)
    (hJ : (jac φ 0).det ≠ 0) : ∃ V, (0 : Pt) ∈ V ∧ Adm k φ V U := by
  have h1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (k : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hc : ContDiff ℝ k φ := contDiff_pi.2 hφ
  have hdet : Continuous fun z => (jac φ z).det := Continuous.matrix_det (continuous_matrix fun i j =>
    ((hφ i).continuous_fderiv (by exact_mod_cast hk)).clm_apply continuous_const)
  obtain ⟨W, hW, h0W, hi⟩ := injOn_near (hc.contDiffAt.of_le (by simpa using h1)) hJ
  exact ⟨(φ ⁻¹' U ∩ {z | (jac φ z).det ≠ 0}) ∩ W, ⟨⟨h0, hJ⟩, h0W⟩,
    ((hU.preimage hc.continuous).inter (isOpen_ne_fun hdet continuous_const)).inter hW, fun z hz => hz.1.1, hi.mono inter_subset_right,
    fun a => (hφ a).contDiffOn, fun z hz => hz.1.2⟩

/-- Coordinates of the second degree in which the first derivatives of the g_μν vanish at the point and g_μν = Mᵀ g(x) M there. -/
theorem exists_normalM {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.det ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    ∃ (V : Set Pt) (φ : Pt → Pt), Adm k φ V U ∧ (0 : Pt) ∈ V ∧ φ 0 = x ∧ gpull g φ 0 = M.transpose * g x * M ∧
      ∀ i j c, pd (fun z => gpull g φ z i j) c 0 = 0 := by
  have hd : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hg.2.2.2 y hy).ne
  obtain ⟨n1, n2⟩ := nrm_flat hg.1 hg.2.1 hg.2.2.1 hd hx
  have hNc : ContDiff ℝ k (nrm g x) := contDiff_pi.2 fun a => nrm_contDiff g x a
  have hN1 : ContDiff ℝ 1 (nrm g x) := contDiff_pi.2 fun a => nrm_contDiff g x a
  have hBc : ContDiff ℝ k fun z : Pt => M.mulVec z := contDiff_pi.2 fun a => mulVec_contDiff M a
  have hB1 : ContDiff ℝ 1 fun z : Pt => M.mulVec z := contDiff_pi.2 fun a => mulVec_contDiff M a
  have hB0 : M.mulVec (0 : Pt) = 0 := Matrix.mulVec_zero M
  have hc := fun y => gpull_comp (g := g) (ψ := nrm g x) (φ := fun z => M.mulVec z) (y := y)
    (hN1.differentiable one_ne_zero _) (hB1.differentiable one_ne_zero _)
  have hj0 : jac (fun z => nrm g x (M.mulVec z)) 0 = M := by rw [(hc 0).1, hB0, n1, one_mul, Einstein1915.Nov18.jac_mulVec]
  have h0 : nrm g x (M.mulVec 0) = x := by rw [hB0, nrm_zero]
  obtain ⟨V, h0V, hV⟩ := adm_near hk (φ := fun z => nrm g x (M.mulVec z)) (contDiff_pi.1 (hNc.comp hBc)) hg.1
    (by rw [h0]; exact hx) (by rw [hj0]; exact hM)
  refine ⟨V, _, hV, h0V, h0, by rw [gpull, hj0, h0], fun i j c => ?_⟩
  have e : (fun z => gpull g (fun z => nrm g x (M.mulVec z)) z i j) = fun z => gpull (gpull g (nrm g x)) (fun z => M.mulVec z) z i j := by
    funext z; rw [(hc z).2]
  rw [e]
  refine gpull_pd_zero (fun a => (mulVec_contDiff M a).contDiffAt) (fun a b => ?_) (fun a b c => ?_) (fun μ a b => pd2_mulVec M μ a b 0) i j c
  · rw [hB0]
    refine (Einstein1915.Nov4.gpull_C2 (fun a => (nrm_contDiff g x a).contDiffAt) (fun a b => ?_) a b).differentiableAt (by norm_num)
    rw [nrm_zero]; exact (hg.2.1 a b).contDiffAt (hg.1.mem_nhds hx)
  · rw [hB0]; exact n2 a b c

theorem inv_sum {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.det ≠ 0) {u v : Fin 4 → ℝ} (h : ∀ σ, u σ = ∑ τ, P σ τ * v τ) (α : Fin 4) :
    ∑ σ, P⁻¹ α σ * u σ = v α := by
  have h1 : u = P.mulVec v := funext h
  have h2 : (P⁻¹).mulVec u = v := by
    rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hP), Matrix.one_mulVec]
  exact congrFun h2 α

/-- A linear substitution x = P x' keeps the properties at the point 0. -/
theorem linear_change {n : ℕ} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {W : Set Pt} (hg : Fld (n + 2 : ℕ) g W) (h0 : (0 : Pt) ∈ W)
    (k0 : ∀ μ ν c, pd (fun z => g z μ ν) c 0 = 0) (hdet : Flat (n + 3) (fun z => (g z).det - (g 0).det) 0)
    (hK : ∀ α, Flat (n + 2) (conG g α) 0) {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.det ≠ 0) :
    gpull g (fun z => P.mulVec z) 0 = P.transpose * g 0 * P ∧ (∀ μ ν c, pd (fun z => gpull g (fun z => P.mulVec z) z μ ν) c 0 = 0) ∧
      Flat (n + 3) (fun z => (gpull g (fun z => P.mulVec z) z).det - (gpull g (fun z => P.mulVec z) 0).det) 0 ∧
      ∀ α, Flat (n + 2) (conG (gpull g fun z => P.mulVec z) α) 0 := by
  have hP0 : P.mulVec (0 : Pt) = 0 := Matrix.mulVec_zero P
  have hc : Continuous fun z : Pt => P.mulVec z := (contDiff_pi.2 fun a => mulVec_contDiff (n := 1) P a).continuous
  have Cg : ∀ a b, ContDiffAt ℝ (n + 2 : ℕ) (fun z => g z a b) 0 := fun a b => (hg.2.1 a b).contDiffAt (hg.1.mem_nhds h0)
  have hd0 : (g 0).det ≠ 0 := (hg.2.2.2 0 h0).ne
  have hl : ∀ (k : WithTop ℕ∞) a, ContDiffAt ℝ k (fun z : Pt => P.mulVec z a) 0 := fun k a => (mulVec_contDiff P a).contDiffAt
  have Cd : ContDiffAt ℝ (n + 2 : ℕ) (fun z => (g z).det) 0 := by
    simp only [Matrix.det_apply]
    exact ContDiffAt.sum fun s _ => (contDiffAt_prod fun i _ => Cg _ _).const_smul _
  have Ck : ∀ α, ContDiffAt ℝ (n + 1 : ℕ) (conG g α) 0 := fun α => conG_Cn (n := (n + 1 : ℕ)) (k := (n + 2 : ℕ)) (by norm_cast) Cg hd0 α
  refine ⟨by rw [gpull, Einstein1915.Nov18.jac_mulVec, hP0], fun μ ν c => ?_, ?_, fun α => ?_⟩
  · refine gpull_pd_zero (hl 2) (fun a b => ?_) (fun a b c => ?_) (fun μ a b => pd2_mulVec P μ a b 0) μ ν c
    · rw [hP0]; exact (Cg a b).differentiableAt (by norm_cast)
    · rw [hP0]; exact k0 a b c
  · have e : (fun z => (gpull g (fun z => P.mulVec z) z).det - (gpull g (fun z => P.mulVec z) 0).det)
        = fun z => P.det ^ 2 * ((fun w => (g w).det - (g 0).det) (P.mulVec z)) := by
      funext z
      rw [(eqDet1 g _ z).1, (eqDet1 g _ 0).1, Einstein1915.Nov18.jac_mulVec, Einstein1915.Nov18.jac_mulVec, hP0]; ring
    rw [e]
    have C1 : ContDiffAt ℝ (n + 2 : ℕ) (fun w => (g w).det - (g 0).det) (P.mulVec 0) := by rw [hP0]; exact Cd.sub contDiffAt_const
    exact Flat.mul_left (n := n + 2) (by omega) contDiffAt_const (C1.comp _ (contDiffAt_pi.2 (hl _)))
      (Flat.comp (n := n + 2) (by omega) (hl _) C1 (by rw [hP0]; exact hdet))
  · have e : (fun y => ∑ σ, P⁻¹ α σ * conG g σ (P.mulVec y)) =ᶠ[𝓝 0] conG (gpull g fun z => P.mulVec z) α := by
      have hW : ∀ᶠ y in 𝓝 (0 : Pt), P.mulVec y ∈ W := hc.continuousAt.eventually (by beta_reduce; rw [hP0]; exact hg.1.mem_nhds h0)
      filter_upwards [hW] with y hy
      have h1 : ∀ σ, conG g σ (P.mulVec y) = ∑ τ, P σ τ * conG (gpull g fun z => P.mulVec z) τ y := fun σ => by
        have := conG_push (g₁ := gpull g fun z => P.mulVec z) (g₂ := g) (Φ := fun z => P.mulVec z) (y := y) EventuallyEq.rfl
          (hg.2.2.1 _ hy) (fun a b => ((hg.2.1 a b).contDiffAt (hg.1.mem_nhds hy)).differentiableAt (by norm_cast)) (hg.2.2.2 _ hy).ne
          (fun a => (mulVec_contDiff P a).contDiffAt) (by rw [Einstein1915.Nov18.jac_mulVec]; exact hP) σ
        simpa only [Einstein1915.Nov18.jac_mulVec, pd2_mulVec, mul_zero, Finset.sum_const_zero, add_zero] using this
      exact inv_sum hP h1 α
    have C1 : ∀ σ, ContDiffAt ℝ (n + 1 : ℕ) (conG g σ) (P.mulVec 0) := fun σ => by rw [hP0]; exact Ck σ
    have C2 : ∀ σ, ContDiffAt ℝ (n + 1 : ℕ) (fun y => conG g σ (P.mulVec y)) 0 := fun σ => (C1 σ).comp _ (contDiffAt_pi.2 (hl _))
    have F1 : ∀ σ, Flat (n + 2) (fun y => conG g σ (P.mulVec y)) 0 := fun σ =>
      Flat.comp (n := n + 1) (φ := fun y => P.mulVec y) (by omega) (hl _) (C1 σ) (by rw [hP0]; exact hK σ)
    have F2 : Flat (n + 2) (fun y => ∑ σ, P⁻¹ α σ * conG g σ (P.mulVec y)) 0 :=
      Flat.sum (n := n + 1) (F := fun σ y => P⁻¹ α σ * conG g σ (P.mulVec y)) (by omega) _
        (fun σ _ => contDiffAt_const.mul (C2 σ)) fun σ _ => Flat.mul_left (n := n + 1) (by omega) contDiffAt_const (C2 σ) (F1 σ)
    exact F2.congr e

end Einstein1915.Nov25
