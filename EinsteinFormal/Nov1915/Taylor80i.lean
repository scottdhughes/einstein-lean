import EinsteinFormal.Core.ChartPolynomial
import EinsteinFormal.Nov1915.Alg80i

/-!
# Lemmas for leg 80i: the Taylor polynomials of √(det g/det g(x)), the g^{μν} and −conG

`exists_jets`: for n ≥ 2 and a metric of class C^{n+2} on an open U containing x, whose first derivatives vanish at x and for which G and its
first derivatives vanish there, the Taylor polynomials at x of √(det g/det g(x)), of the inverse matrix of g and of −conG meet the conditions on σ, b and H in
`EinsteinCore.Wave.exists_chart_polynomial`. (`conG g α` is −Σ_μν g^{μν} `chr`, so −conG is the sum of g^{μν} with the symbols `chr`.)
-/

namespace Einstein1915.Nov25
open Einstein1915.Nov4 Einstein1915.Nov11 Einstein1916.Hamilton Filter Topology Set Finset EinsteinCore.Jet EinsteinCore.Wave
open MvPolynomial (pderiv X C homogeneousComponent)

theorem dd_eq (f : Pt → ℝ) (a : Fin 4) : dd f a = pd f a := rfl

theorem dd_sub_at {f h : Pt → ℝ} {z : Pt} (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) (a : Fin 4) :
    dd (fun y => f y - h y) a z = dd f a z - dd h a z := by
  simp only [dd]; rw [fderiv_fun_sub hf hh]; rfl

theorem hc_split {B : Matrix (Fin 4) (Fin 4) ℝ} {H : Fin 4 → MvPolynomial (Fin 4) ℝ} {σ : MvPolynomial (Fin 4) ℝ}
    (h : dv H - box B σ ∈ ordI (Fin 4) ℝ 2) :
    (dv fun l => homogeneousComponent 1 (H l)) = box B (homogeneousComponent 2 σ) ∧
    (dv fun l => homogeneousComponent 2 (H l)) = box B (homogeneousComponent 3 σ) := by
  have e : ∀ d < 2, homogeneousComponent d (dv H) = homogeneousComponent d (box B σ) := fun d hd => hc_congr fun m hm => by
    have := h m (by omega)
    rw [AddMonoidAlgebra.coeff_sub, sub_apply] at this; linarith
  exact ⟨by rw [← hc_dv, ← hc_box, e 0 (by norm_num)], by rw [← hc_dv, ← hc_box, e 1 (by norm_num)]⟩

theorem flat_two {f : Pt → ℝ} {x : Pt} : Flat 2 f x ↔ f x = 0 ∧ ∀ a, pd f a x = 0 :=
  ⟨fun h => ⟨h.1, fun a => (h.2 a).1⟩, fun h => ⟨h.1, fun a => ⟨h.2 a, fun _ => trivial⟩⟩⟩

theorem pev_sub (p q : MvPolynomial (Fin 4) ℝ) (x y : Pt) : pev (p - q) x y = pev p x y - pev q x y := by simp [pev]

section Jets

variable {n : ℕ} (hn : 2 ≤ n) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld ((n + 2 : ℕ) : WithTop ℕ∞) g U)
  {x : Pt} (hx : x ∈ U) (h0 : ∀ a b c, pd (fun w => g w a b) c x = 0)
include hn hg

theorem fld3_of : Fld 3 g U := ⟨hg.1, fun μ ν => (hg.2.1 μ ν).of_le (by exact_mod_cast (by omega : 3 ≤ n + 2)), hg.2.2⟩

include hx h0

/-- e^{lg √−g − lg √−g(x)} and lg √−g − lg √−g(x) + 1 differ by a function flat of order 4. -/
theorem lgs_exp : Flat 4 (fun y => lgs g y - lgs g x + 1 - Real.exp (lgs g y - lgs g x)) x := by
  have hg3 := fld3_of hn hg
  obtain ⟨hU, hC2, hs, hd⟩ := fld_two hg3
  obtain ⟨-, -, z3⟩ := flat_zero hU hC2 hs hd hx h0
  have cl : ContDiffAt ℝ (3 : ℕ) (lgs g) x := lgs_C2 (n := 3) (C3at hg3 hx) (hd x hx)
  have cu : ContDiffAt ℝ (3 : ℕ) (fun y => lgs g y - lgs g x) x := cl.sub contDiffAt_const
  have ce : ContDiffAt ℝ (3 : ℕ) (fun y => Real.exp (lgs g y - lgs g x)) x := cu.exp
  have d1 : ∀ a, dd (fun y => lgs g y - lgs g x) a = dd (lgs g) a := fun a => by
    funext z; simp only [dd]; rw [fderiv_sub_const]
  have d2 : ∀ a, ∀ᶠ z in 𝓝 x, dd (fun y => Real.exp (lgs g y - lgs g x)) a z = Real.exp (lgs g z - lgs g x) * dd (lgs g) a z := fun a => by
    filter_upwards [ev_diff (n := 2) cu] with z hz
    rw [← d1 a]; simp only [dd]; rw [fderiv_exp hz]; rfl
  have f1 : Flat 2 (fun z => 1 - Real.exp (lgs g z - lgs g x)) x := by
    refine ⟨by simp, fun a => ⟨?_, fun _ => trivial⟩⟩
    have h1 : dd (fun z => 1 - Real.exp (lgs g z - lgs g x)) a x = -dd (fun z => Real.exp (lgs g z - lgs g x)) a x := by
      simp only [dd]; rw [fderiv_const_sub]; rfl
    rw [h1, (d2 a).self_of_nhds, dd_eq, z3 a, mul_zero, neg_zero]
  refine ⟨by simp, fun a => ?_⟩
  have c1 : ContDiffAt ℝ (2 : ℕ) (dd (lgs g) a) x := contDiffAt_dd cl a
  have c2 : ContDiffAt ℝ (2 : ℕ) (fun z => 1 - Real.exp (lgs g z - lgs g x)) x :=
    contDiffAt_const.sub (ce.of_le (by exact_mod_cast (by norm_num : 2 ≤ 3)))
  refine Flat.congr ?_ (Flat.mul (k := 3) (a := 1) (b := 2) (by norm_num) (by norm_num) c1 c2 ⟨z3 a, fun _ => trivial⟩ f1)
  filter_upwards [d2 a, ev_diff (n := 2) cu, ev_diff (n := 2) ce] with z hz h1 h2
  have h3 : dd (fun y => lgs g y - lgs g x + 1 - Real.exp (lgs g y - lgs g x)) a z
      = dd (fun y => lgs g y - lgs g x) a z - dd (fun y => Real.exp (lgs g y - lgs g x)) a z := by
    simp only [dd]; rw [fderiv_fun_sub (h1.add_const 1) h2, fderiv_add_const]; rfl
  rw [h3, hz, d1]; ring

variable (hG : scal g (ricci g) x = 0) (hG1 : ∀ c, pd (scal g (ricci g)) c x = 0)
include hG hG1

theorem exists_jets : ∃ (σ : MvPolynomial (Fin 4) ℝ) (b : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℝ) (H : Fin 4 → MvPolynomial (Fin 4) ℝ),
    Flat (n + 3) (fun y => Real.exp (lgs g y - lgs g x) - pev σ x y) x ∧
    (∀ j l, Flat (n + 3) (fun y => (g y)⁻¹ j l - pev (b j l) x y) x) ∧
    (∀ l, Flat (n + 2) (fun y => conG g l y + pev (H l) x y) x) ∧
    σ - 1 ∈ ordI (Fin 4) ℝ 2 ∧ (∀ j l, b j l - C ((g x)⁻¹ j l) ∈ ordI (Fin 4) ℝ 2) ∧ (∀ l, H l ∈ ordI (Fin 4) ℝ 1) ∧
    (dv fun l => homogeneousComponent 1 (H l)) = box (g x)⁻¹ (homogeneousComponent 2 σ) ∧
    (dv fun l => homogeneousComponent 2 (H l)) = box (g x)⁻¹ (homogeneousComponent 3 σ) := by
  have hg3 := fld3_of hn hg
  obtain ⟨hU, hC2, hs, hd⟩ := fld_two hg3
  obtain ⟨z1, z2, z3⟩ := flat_zero hU hC2 hs hd hx h0
  have Cg : ∀ a b, ContDiffAt ℝ (n + 2 : ℕ) (fun z => g z a b) x := fun a b => (hg.2.1 a b).contDiffAt (hU.mem_nhds hx)
  have hdx : (g x).det ≠ 0 := (hd x hx).ne
  have cl : ContDiffAt ℝ (n + 2 : ℕ) (lgs g) x := lgs_C2 Cg (hd x hx)
  have ce : ContDiffAt ℝ (n + 2 : ℕ) (fun y => Real.exp (lgs g y - lgs g x)) x := (cl.sub contDiffAt_const).exp
  have ci : ∀ j l, ContDiffAt ℝ (n + 2 : ℕ) (fun y => (g y)⁻¹ j l) x := fun j l => contDiffAt_inv Cg hdx j l
  have cH : ∀ l, ContDiffAt ℝ (n + 1 : ℕ) (conG g l) x := fun l =>
    conG_Cn (n := (n + 1 : ℕ)) (k := (n + 2 : ℕ)) (by exact_mod_cast le_rfl) Cg hdx l
  have cp : ∀ (p : MvPolynomial (Fin 4) ℝ) (k : ℕ), ContDiffAt ℝ k (pev p x) x := fun p k => (pev_contDiff p x).contDiffAt
  obtain ⟨σ, -, hσ⟩ := exists_taylor (n + 2) ce
  choose b _ hb using fun j l => exists_taylor (n + 2) (ci j l)
  choose H _ hH using fun l => exists_taylor (n + 1) (f := fun y => -conG g l y) (cH l).neg
  have hH' : ∀ l, Flat (n + 2) (fun y => conG g l y + pev (H l) x y) x := fun l => by
    have := (hH l).neg (n := n + 1) le_rfl ((cH l).neg.sub (cp _ _))
    refine Flat.congr (Eventually.of_forall fun z => ?_) this
    ring
  have he0 : ∀ l, conG g l x = 0 := fun l => by simp [conG, Γ, z1]
  -- the exponential to the first order
  have hL := lgs_exp hn hg hx h0
  have hLσ : Flat 4 (fun y => lgs g y - lgs g x + 1 - pev σ x y) x := by
    have c3 : ∀ {k : ℕ}, k ≤ n + 2 → ContDiffAt ℝ k (lgs g) x := fun hk => cl.of_le (by exact_mod_cast hk)
    have := hL.add (n := 3) (by norm_num)
      ((((c3 (by omega)).sub contDiffAt_const).add contDiffAt_const).sub ((c3 (by omega)).sub contDiffAt_const).exp)
      ((((c3 (by omega)).sub contDiffAt_const).exp).sub (cp σ 3)) (hσ.mono (by omega : 4 ≤ n + 2 + 1))
    refine Flat.congr (Eventually.of_forall fun z => ?_) this
    ring
  refine ⟨σ, b, H, hσ, hb, hH', ?_, fun j l => ?_, fun l => ?_, ?_⟩
  · rw [← flat_pev_iff (x := x), flat_two]
    have e : pev (σ - 1) x = fun y => pev σ x y - 1 := by funext y; simp [pev]
    have h1 := hLσ.1
    refine ⟨by rw [e]; simp only at h1 ⊢; linarith, fun a => ?_⟩
    have h2 := (hLσ.2 a).1
    have e2 : dd (fun y => lgs g y - lgs g x + 1 - pev σ x y) a x = dd (lgs g) a x - dd (pev σ x) a x := by
      have k1 : DifferentiableAt ℝ (lgs g) x := cl.differentiableAt (by simp)
      simp only [dd]
      rw [fderiv_fun_sub ((k1.sub_const _).add_const 1) ((cp σ 1).differentiableAt (by simp)), fderiv_add_const, fderiv_sub_const]; rfl
    rw [e2, dd_eq, z3 a] at h2
    have e3 : pd (pev (σ - 1) x) a x = dd (pev σ x) a x := by rw [e, ← dd_eq]; simp only [dd]; rw [fderiv_sub_const]
    rw [e3]; linarith
  · rw [← flat_pev_iff (x := x), flat_two]
    have e : pev (b j l - C ((g x)⁻¹ j l)) x = fun y => pev (b j l) x y - (g x)⁻¹ j l := by funext y; simp [pev]
    have h1 := (hb j l).1
    refine ⟨by rw [e]; simp only at h1 ⊢; linarith, fun a => ?_⟩
    have h2 := (((hb j l).mono (by omega : 2 ≤ n + 2 + 1)).2 a).1
    have e2 : dd (fun y => (g y)⁻¹ j l - pev (b j l) x y) a x = gd g a x j l - dd (pev (b j l) x) a x := by
      simp only [dd]
      rw [fderiv_fun_sub ((ci j l).differentiableAt (by simp)) ((cp (b j l) 1).differentiableAt (by simp))]; rfl
    rw [e2, z2] at h2
    have e3 : pd (pev (b j l - C ((g x)⁻¹ j l)) x) a x = dd (pev (b j l) x) a x := by
      rw [e, ← dd_eq]; simp only [dd]; rw [fderiv_sub_const]
    rw [e3]; linarith
  · rw [← flat_pev_iff (x := x)]
    refine ⟨?_, fun _ => trivial⟩
    have h1 := (hH' l).1
    have h2 := he0 l
    simp only at h1; linarith
  · refine hc_split ?_
    rw [← flat_pev_iff (x := x)]
    -- the equation for G at x and its first derivatives
    obtain ⟨s1, -, s2⟩ := scal_jet hg3 hx h0
    have c1 : ∀ {k l : ℕ}, k + 1 ≤ l → l ≤ n + 1 → ∀ a α, ContDiffAt ℝ k (dd (conG g α) a) x := fun hk hl a α =>
      contDiffAt_dd ((cH α).of_le (by exact_mod_cast hk.trans hl)) a
    have cL2 : ∀ i j, ContDiffAt ℝ (1 : ℕ) (dd (dd (lgs g) j) i) x := fun i j =>
      contDiffAt_dd (contDiffAt_dd (cl.of_le (by exact_mod_cast (by omega : 1 + 1 + 1 ≤ n + 2))) j) i
    have cA : ∀ l, ContDiffAt ℝ (1 : ℕ) (fun y => dd (conG g l) l y) x := fun l => c1 (k := 1) (l := 2) le_rfl (by omega) l l
    have hD : Flat 2 (fun y => ∑ α, dd (conG g α) α y + ∑ i, ∑ j, (g x)⁻¹ i j * dd (dd (lgs g) j) i y) x := by
      have k1 : ∀ i j, DifferentiableAt ℝ (fun y => (g x)⁻¹ i j * dd (dd (lgs g) j) i y) x := fun i j =>
        ((cL2 i j).differentiableAt (by simp)).const_mul _
      have k2 : ∀ α, DifferentiableAt ℝ (dd (conG g α) α) x := fun α => (cA α).differentiableAt (by simp)
      have k3 : ∀ i j, (g x)⁻¹ i j = (g x)⁻¹ j i := fun i j => by
        have : (g x).IsSymm := Matrix.IsSymm.ext fun a b => hs x hx b a
        exact (this.inv.apply i j).symm
      rw [flat_two]
      constructor
      · rw [hG] at s1
        rw [s1, sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => (g x)⁻¹ i j * dd (dd (lgs g) j) i x)]
        refine congrArg (_ + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
        rw [k3]; rfl
      · intro c
        have s2' := s2 c
        rw [hG1] at s2'
        rw [s2', Einstein1915.Nov4.pd_add (DifferentiableAt.fun_sum fun α _ => k2 α)
          (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => k1 i j), pd_sum k2, pd_sum2 k1]
        rw [sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => pd (fun y => (g x)⁻¹ i j * dd (dd (lgs g) j) i y) c x)]
        refine congrArg (_ + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
        rw [pd_const_mul ((cL2 j i).differentiableAt (by simp)), k3]; rfl
    have hA : ∀ l, Flat 2 (fun y => dd (conG g l) l y + pev (pderiv l (H l)) x y) x := fun l => by
      have := (((hH' l).mono (by omega : 3 ≤ n + 2)).2 l)
      refine Flat.congr ?_ this
      filter_upwards [ev_diff (n := n) (cH l)] with z hz
      rw [← dd_pev]; simp only [dd]
      rw [fderiv_fun_add hz ((pev_contDiff (H l) x (n := 1)).differentiable (by norm_num) z)]; rfl
    have hS : ∀ i j, Flat 2 (fun y => dd (dd (lgs g) j) i y - pev (pderiv i (pderiv j σ)) x y) x := fun i j => by
      have e1 : dd (fun y => lgs g y - lgs g x + 1 - pev σ x y) j =ᶠ[𝓝 x] fun y => dd (lgs g) j y - pev (pderiv j σ) x y := by
        filter_upwards [ev_diff (n := n + 1) cl] with z hz
        rw [← dd_pev]; simp only [dd]
        rw [fderiv_fun_sub ((hz.sub_const _).add_const 1) ((pev_contDiff σ x (n := 1)).differentiable (by norm_num) z),
          fderiv_add_const, fderiv_sub_const]; rfl
      refine Flat.congr ((dd_congr e1 i).trans ?_) ((hLσ.2 j).2 i)
      filter_upwards [ev_diff (n := n) (contDiffAt_dd (n := n + 1) cl j)] with z hz
      rw [show pev (pderiv i (pderiv j σ)) x z = dd (pev (pderiv j σ) x) i z by rw [dd_pev]]
      exact dd_sub_at hz ((pev_contDiff (pderiv j σ) x (n := 1)).differentiable (by norm_num) z) i
    have cA' : ∀ l, ContDiffAt ℝ (1 : ℕ) (fun y => dd (conG g l) l y + pev (pderiv l (H l)) x y) x := fun l => (cA l).add (cp _ 1)
    have cS' : ∀ i j, ContDiffAt ℝ (1 : ℕ) (fun y => (g x)⁻¹ i j * (dd (dd (lgs g) j) i y - pev (pderiv i (pderiv j σ)) x y)) x :=
      fun i j => contDiffAt_const.mul ((cL2 i j).sub (cp _ 1))
    have cD : ContDiffAt ℝ (1 : ℕ) (fun y => ∑ α, dd (conG g α) α y + ∑ i, ∑ j, (g x)⁻¹ i j * dd (dd (lgs g) j) i y) x :=
      (ContDiffAt.sum fun α _ => cA α).add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => contDiffAt_const.mul (cL2 i j))
    have t1 := Flat.sum (k := 2) (n := 1) (by norm_num) Finset.univ (fun l _ => cA' l) fun l _ => hA l
    have t2 := Flat.sum (k := 2) (n := 1) (by norm_num) Finset.univ (fun i _ => ContDiffAt.sum fun j (_ : j ∈ Finset.univ) => cS' i j) fun i _ =>
      Flat.sum (k := 2) (n := 1) (by norm_num) Finset.univ (fun j _ => cS' i j) fun j _ =>
        Flat.mul_left (by norm_num) contDiffAt_const ((cL2 i j).sub (cp _ 1)) (hS i j)
    have t3 := (t1.add (n := 1) (by norm_num) (ContDiffAt.sum fun l _ => cA' l)
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => cS' i j) t2).sub (n := 1) (by norm_num)
      ((ContDiffAt.sum fun l _ => cA' l).add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => cS' i j)) cD hD
    refine Flat.congr (Eventually.of_forall fun y => ?_) t3
    have e4 : pev (dv H - box (g x)⁻¹ σ) x y
        = ∑ l, pev (pderiv l (H l)) x y - ∑ i, ∑ j, (g x)⁻¹ i j * pev (pderiv i (pderiv j σ)) x y := by
      simp only [pev, dv_apply, box_apply, map_sub, map_sum, map_mul, MvPolynomial.eval_C]
    rw [e4]
    simp only [mul_sub, sum_add_distrib, sum_sub_distrib]
    ring

end Jets

end Einstein1915.Nov25
