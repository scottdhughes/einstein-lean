import EinsteinFormal.Nov1915.Proofs80g
import EinsteinFormal.Nov1915.Statements80h
import EinsteinFormal.Nov1915.Alg80h

/-!
# Proofs: √−g to the third order and Σ_μν g^{μν} Γ^α_μν to the second order at a point, leg 80h

Proves `CoordThird` and `CoordThirdFlat` of `EinsteinFormal.Nov1915.Statements80h`. (i): in every chart
G = Σ_α ∂/∂x_α (Σ_μν g^{μν} Γ^α_μν) + Σ_μν g^{μν} ∂² lg √−g/∂x_μ∂x_ν + a remainder (`scal_split`, from leg 3's `eq12_13`), and the
remainder is a sum of products of two factors that both vanish where the first derivatives of the g_μν do (`rem_flat`). So there G
and its first derivatives are those of the first two terms (`scal_jet`); G in new coordinates is G at the corresponding point
(`scal_chart`). (ii): at a point with g_μν = diag(−1, −1, −1, 1) and vanishing first derivatives, the third derivatives of lg √−g
and the second derivatives of Σ_μν g^{μν} Γ^α_μν are linear in the third derivatives of the g_μν (`flat_third`). The substitution
x_a = x⁰_a + x'_a + (1/24) ε_a Σ C_{a,bcdf} x'_b x'_c x'_d x'_f (`qrt`) leaves the g_μν and their first and second derivatives at
the point as they are and adds Σ_a ε_a g_am C_{a,ijkl} + Σ_b ε_b g_ib C_{b,mjkl}, here C_{m,ijkl} + C_{i,mjkl}, to the third
derivatives of g_im (`gpull_qrt_jet`); the coefficients come from `solve_quartic` of `Alg80h` (`qrt_coords`). `CoordThirdFlat`:
forward from (i); backward, leg 51f's normal coordinates and leg 80f's substitution of the third degree with W = 0, here of class
C⁴ (`exists_normal4`, `coords_flat4`), then (ii) with a = 0 and K = 0. `quartic_forms`: the forms of the fourth degree in the
substitution as functions, with their normalisation (`qrt_eq` has the substitution). `coordThird_flrw`: ds² = −(1 + t³)(dx_1² +
dx_2² + dx_3²) + dt² at the origin, where G = 0 and ∂G/∂t = 18; the coordinates of leg 80f with W = 0 exist there, and in no
coordinates of the kind in (i) do all third derivatives of lg √−g' and all second derivatives of Σ_μν g'^{μν} Γ'^α_μν vanish.
-/

set_option autoImplicit false

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11 Filter Topology Matrix Finset
open scoped ContDiff
open Einstein1916.Hamilton (Fld Lor sg sg_sq H2 H2_sy Tf Gsc gsc_at gsc_eq gsc_gpull gpull_fld inv_eta Pq Pq_cd Pq_d pd_Pq
  pd_quad flat_fld cub cub_cd mulVec_contDiff pd2_mulVec flat0)
open Einstein1916.Grundlage (flatMetric)

/-! ## Rules at a point, to the third order -/

/-- Functions that agree near a point have the same third derivatives there. -/
theorem pd3_congr {f h : Pt → ℝ} {y : Pt} (e : f =ᶠ[𝓝 y] h) (a b c : Fin 4) : pd3 f a b c y = pd3 h a b c y := by
  have e' : pd2 f a b =ᶠ[𝓝 y] pd2 h a b := by filter_upwards [e.eventually_nhds] with z hz using pd2_congr hz a b
  rw [pd3, pd3, pd_eq_of_eventuallyEq e' c]

/-- The second derivatives of −f. -/
theorem pd2_neg (f : Pt → ℝ) (c d : Fin 4) (y : Pt) : pd2 (fun z => -f z) c d y = -pd2 f c d y := by
  have : pd (fun z => -f z) c = fun z => -pd f c z := funext fun z => pd_neg f c
  rw [pd2, this, pd_neg]; rfl

/-- The product rule to the second order. -/
theorem pd2_mul {f u : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 2 f y) (hu : ContDiffAt ℝ 2 u y) (c d : Fin 4) :
    pd2 (fun z => f z * u z) c d y
      = f y * pd2 u c d y + pd u c y * pd f d y + (u y * pd2 f c d y + pd f c y * pd u d y) := by
  have hfd := hf.differentiableAt (by norm_num)
  have hud := hu.differentiableAt (by norm_num)
  have hev : pd (fun z => f z * u z) c =ᶠ[𝓝 y] fun z => f z * pd u c z + u z * pd f c z := by
    filter_upwards [hf.eventually (by simp), hu.eventually (by simp)] with z hfz huz
    exact pd_mul (hfz.differentiableAt (by norm_num)) (huz.differentiableAt (by norm_num)) c
  rw [pd2, pd_eq_of_eventuallyEq hev d,
    pd_add (hfd.fun_mul (differentiableAt_pd hu c)) (hud.fun_mul (differentiableAt_pd hf c)),
    pd_mul hfd (differentiableAt_pd hu c), pd_mul hud (differentiableAt_pd hf c)]
  rfl

/-- The product rule to the second order where the first factor has vanishing first derivatives and the second vanishes. -/
theorem pd2_mul_stat {f u : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 2 f y) (hu : ContDiffAt ℝ 2 u y) (f1 : ∀ c, pd f c y = 0)
    (u0 : u y = 0) (c d : Fin 4) : pd2 (fun z => f z * u z) c d y = f y * pd2 u c d y := by
  rw [pd2_mul hf hu, f1, f1, u0]; ring

/-- The third derivatives of a sum of two functions. -/
theorem pd3_add2 {f h : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 3 f y) (hh : ContDiffAt ℝ 3 h y) (a b c : Fin 4) :
    pd3 (fun z => f z + h z) a b c y = pd3 f a b c y + pd3 h a b c y := by
  have hev : pd (fun z => f z + h z) a =ᶠ[𝓝 y] fun z => pd f a z + pd h a z := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz hhz
    exact pd_add (hfz.differentiableAt (by norm_num)) (hhz.differentiableAt (by norm_num)) a
  show pd2 (pd _ a) b c y = _
  rw [pd2_congr hev b c, pd2_add2 (contDiffAt_pd hf (by norm_num) a) (contDiffAt_pd hh (by norm_num) a)]
  rfl

/-- The third derivatives of a sum over an index. -/
theorem pd3_sum4 {F : Fin 4 → Pt → ℝ} {y : Pt} (hF : ∀ i, ContDiffAt ℝ 3 (F i) y) (a b c : Fin 4) :
    pd3 (fun z => ∑ i, F i z) a b c y = ∑ i, pd3 (F i) a b c y := by
  have hev : pd (fun z => ∑ i, F i z) a =ᶠ[𝓝 y] fun z => ∑ i, pd (F i) a z := by
    filter_upwards [eventually_all.2 fun i => (hF i).eventually (by simp)] with z hz
    exact pd_sum (fun i => (hz i).differentiableAt (by norm_num)) a
  show pd2 (pd _ a) b c y = _
  rw [pd2_congr hev b c, pd2_sum4 fun i => contDiffAt_pd (hF i) (by norm_num) a]
  rfl

/-- The product rule to the third order where the second factor vanishes with its first and second derivatives. -/
theorem pd3_mul_flat {f u : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 3 f y) (hu : ContDiffAt ℝ 3 u y) (u0 : u y = 0)
    (u1 : ∀ c, pd u c y = 0) (u2 : ∀ c d, pd2 u c d y = 0) :
    (∀ c, pd (fun z => f z * u z) c y = 0) ∧ (∀ c d, pd2 (fun z => f z * u z) c d y = 0) ∧
      ∀ a b c, pd3 (fun z => f z * u z) a b c y = f y * pd3 u a b c y := by
  have hf2 : ContDiffAt ℝ 2 f y := hf.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u y := hu.of_le (by norm_num)
  obtain ⟨p1, p2⟩ := pd2_mul_flat hf2 hu2 u0 u1
  refine ⟨p1, fun c d => by rw [p2, u2, mul_zero], fun a b c => ?_⟩
  have hev : pd (fun z => f z * u z) a =ᶠ[𝓝 y] fun z => f z * pd u a z + u z * pd f a z := by
    filter_upwards [hf.eventually (by simp), hu.eventually (by simp)] with z hfz huz
    exact pd_mul (hfz.differentiableAt (by norm_num)) (huz.differentiableAt (by norm_num)) a
  have hua : ContDiffAt ℝ 2 (pd u a) y := contDiffAt_pd hu (by norm_num) a
  have hfa : ContDiffAt ℝ 2 (pd f a) y := contDiffAt_pd hf (by norm_num) a
  show pd2 (pd _ a) b c y = _
  rw [pd2_congr hev b c, pd2_add2 (hf2.mul hua) (hu2.mul hfa), (pd2_mul_flat hf2 hua (u1 a) fun c => u2 a c).2,
    pd2_mul hu2 hfa, u0, u1, u1, u2]
  simp only [mul_zero, zero_mul, add_zero]
  rfl

/-- The third derivatives do not depend on the order: the first two. -/
theorem pd3_comm12 {f : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 3 f y) (a b c : Fin 4) : pd3 f a b c y = pd3 f b a c y := by
  have e : pd2 f a b =ᶠ[𝓝 y] pd2 f b a := by
    filter_upwards [hf.eventually (by simp)] with z hz using pd2_comm (hz.of_le (by norm_num)) a b
  rw [pd3, pd3, pd_eq_of_eventuallyEq e c]

/-- The third derivatives do not depend on the order: the last two. -/
theorem pd3_comm23 {f : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 3 f y) (a b c : Fin 4) : pd3 f a b c y = pd3 f a c b y :=
  pd2_comm (contDiffAt_pd hf (by norm_num) a) b c

/-- A function of a function u whose first and second derivatives vanish at the point: the third derivatives. -/
theorem pd3_scomp {u : Pt → ℝ} {F : ℝ → ℝ} {y : Pt} (hu : ContDiffAt ℝ 3 u y) (hF : ContDiffAt ℝ 3 F (u y))
    (u1 : ∀ a, pd u a y = 0) (u2 : ∀ a b, pd2 u a b y = 0) (a b c : Fin 4) :
    pd3 (fun z => F (u z)) a b c y = deriv F (u y) * pd3 u a b c y := by
  have hev : pd (fun z => F (u z)) a =ᶠ[𝓝 y] fun z => deriv F (u z) * pd u a z := by
    filter_upwards [hu.eventually (by simp), hu.continuousAt.eventually (hF.eventually (by simp))] with z hz1 hz2
    have h := (hz2.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt z (hz1.differentiableAt (by norm_num)).hasFDerivAt
    show fderiv ℝ (F ∘ u) z (Pi.single a 1) = _
    rw [h.fderiv]; rfl
  have hD : ContDiffAt ℝ 2 (fun z => deriv F (u z)) y := by
    have : ContDiffAt ℝ 2 (deriv F) (u y) := (hF.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    exact this.comp y (hu.of_le (by norm_num))
  show pd2 (pd _ a) b c y = _
  rw [pd2_congr hev b c, (pd2_mul_flat hD (contDiffAt_pd hu (by norm_num) a) (u1 a) fun c => u2 a c).2]
  rfl

/-! ## lg √−g and Σ_μν g^{μν} Γ^α_μν -/

/-- `lgdet` of this leg is `lgs` of leg 80, lg √−g. -/
theorem lgdet_eq : lgdet = lgs := rfl

/-! ## Functions that vanish with their first derivatives at a point -/

/-- F is differentiable at y and vanishes there with its first derivatives. -/
def Flat1 (F : Pt → ℝ) (y : Pt) : Prop := DifferentiableAt ℝ F y ∧ F y = 0 ∧ ∀ c, pd F c y = 0

/-- A product of two functions that vanish at a point vanishes there with its first derivatives. -/
theorem Flat1.prod {u v : Pt → ℝ} {y : Pt} (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) (u0 : u y = 0)
    (v0 : v y = 0) : Flat1 (fun z => u z * v z) y :=
  ⟨hu.fun_mul hv, by simp only [u0, zero_mul], fun c => by rw [pd_mul hu hv, u0, v0]; ring⟩

/-- A multiple f F of a function F that vanishes with its first derivatives does so too. -/
theorem Flat1.mul_left {f F : Pt → ℝ} {y : Pt} (hf : DifferentiableAt ℝ f y) (hF : Flat1 F y) : Flat1 (fun z => f z * F z) y :=
  ⟨hf.fun_mul hF.1, by simp only [hF.2.1, mul_zero], fun c => by rw [pd_mul hf hF.1, hF.2.1, hF.2.2]; ring⟩

/-- A difference of two functions that vanish with their first derivatives does so too. -/
theorem Flat1.sub {F H : Pt → ℝ} {y : Pt} (hF : Flat1 F y) (hH : Flat1 H y) : Flat1 (fun z => F z - H z) y :=
  ⟨hF.1.fun_sub hH.1, by simp only [hF.2.1, hH.2.1, sub_zero], fun c => by rw [pd_sub hF.1 hH.1, hF.2.2, hH.2.2, sub_zero]⟩

/-- A sum over an index of functions that vanish with their first derivatives does so too. -/
theorem Flat1.sum {F : Fin 4 → Pt → ℝ} {y : Pt} (hF : ∀ i, Flat1 (F i) y) : Flat1 (fun z => ∑ i, F i z) y :=
  ⟨DifferentiableAt.fun_sum fun i _ => (hF i).1, sum_eq_zero fun i _ => (hF i).2.1, fun c => by
    rw [pd_sum fun i => (hF i).1]; exact sum_eq_zero fun i _ => (hF i).2.2 c⟩

/-! ## G as a divergence, the second derivatives of lg √−g and a remainder -/

/-- The terms of G that are products of two factors, each of which vanishes where the first derivatives of the g_μν do:
Σ_μν g^{μν} (Σ_lρ {μl, ρ}{ρν, l} − Σ_ρ {μν, ρ} ∂lg√−g/∂x_ρ) − Σ_μνα Γ^α_μν ∂g^{μν}/∂x_α. -/
noncomputable def Rem (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ :=
  ∑ μ, ∑ ν, ((g y)⁻¹ μ ν * (∑ l, ∑ ρ, chr g μ l ρ y * chr g ρ ν l y - ∑ ρ, chr g μ ν ρ y * pd (lgs g) ρ y)
    - ∑ α, Γ g μ ν α y * gd g α y μ ν)

/-- The [μν, α] are of class C^n where the g_μν are of class C^{n+1}. -/
theorem br_Cn {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} {n k : WithTop ℕ∞} (hk : n + 1 ≤ k)
    (hg : ∀ a b, ContDiffAt ℝ k (fun z => g z a b) y) (μ ν α : Fin 4) : ContDiffAt ℝ n (br g μ ν α) y :=
  contDiffAt_const.mul (((contDiffAt_pd (hg μ α) hk ν).add (contDiffAt_pd (hg ν α) hk μ)).sub (contDiffAt_pd (hg μ ν) hk α))

/-- The {μν, σ} are of class C^n where the g_μν are of class C^{n+1} and det g ≠ 0. -/
theorem chr_Cn {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} {n k : WithTop ℕ∞} (hk : n + 1 ≤ k)
    (hg : ∀ a b, ContDiffAt ℝ k (fun z => g z a b) y) (hd : (g y).det ≠ 0) (μ ν σ : Fin 4) : ContDiffAt ℝ n (chr g μ ν σ) y :=
  ContDiffAt.sum fun α _ => (contDiffAt_inv (fun i j => (hg i j).of_le (le_self_add.trans hk)) hd σ α).mul (br_Cn hk hg μ ν α)

/-- Σ_μν g^{μν} Γ^α_μν is of class C^n where the g_μν are of class C^{n+1} and det g ≠ 0. -/
theorem conG_Cn {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} {n k : WithTop ℕ∞} (hk : n + 1 ≤ k)
    (hg : ∀ a b, ContDiffAt ℝ k (fun z => g z a b) y) (hd : (g y).det ≠ 0) (α : Fin 4) : ContDiffAt ℝ n (conG g α) y :=
  ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ =>
    (contDiffAt_inv (fun i j => (hg i j).of_le (le_self_add.trans hk)) hd μ ν).mul (chr_Cn hk hg hd μ ν α).neg

section Field

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
  (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hd : ∀ y ∈ U, (g y).det < 0) {y : Pt} (hy : y ∈ U)
include hU hC2 hs hd hy

/-- G = Σ_α ∂/∂x_α (Σ_μν g^{μν} Γ^α_μν) + Σ_μν g^{μν} ∂² lg√−g/∂x_μ∂x_ν + the remainder, in every chart. -/
theorem scal_split : scal g (ricci g) y
    = ∑ α, pd (conG g α) α y + ∑ μ, ∑ ν, (g y)⁻¹ μ ν * pd2 (lgs g) μ ν y + Rem g y := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hr : ∀ μ ν, ricci g μ ν y = -(∑ l, pd (chr g μ ν l) l y) + ∑ l, ∑ ρ, chr g μ l ρ y * chr g ρ ν l y
      + (pd2 (lgs g) μ ν y - ∑ ρ, chr g μ ν ρ y * pd (lgs g) ρ y) := fun μ ν => by
    rw [(eq12_13 U g hU hC2 hs hdet y hy μ ν).1, (eq12_13 U g hU hC2 hs hdet y hy μ ν).2, S13b_eq_cov hU hC2 hs hd hy]
    rfl
  have hc : ∀ α, pd (conG g α) α y = ∑ μ, ∑ ν, ((g y)⁻¹ μ ν * -pd (chr g μ ν α) α y + Γ g μ ν α y * gd g α y μ ν) :=
    fun α => by
      show pd (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * Γ g μ ν α z) α y = _
      rw [pd_sum2 fun μ ν => (inv_d hU hC2 hdet hy μ ν).fun_mul (Γ_d hU hC2 hdet hy μ ν α)]
      refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
      rw [pd_mul (inv_d hU hC2 hdet hy μ ν) (Γ_d hU hC2 hdet hy μ ν α)]
      have : pd (Γ g μ ν α) α y = -pd (chr g μ ν α) α y := pd_neg _ _
      rw [this]; rfl
  have hsw : ∑ α, pd (conG g α) α y
      = ∑ μ, ∑ ν, ∑ α, ((g y)⁻¹ μ ν * -pd (chr g μ ν α) α y + Γ g μ ν α y * gd g α y μ ν) := by
    simp only [hc]; rw [sum_comm]; exact sum_congr rfl fun μ _ => sum_comm
  rw [hsw]
  simp only [scal, hr, Rem, ← sum_add_distrib]
  refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
  simp only [sum_add_distrib, mul_neg, sum_neg_distrib, ← mul_sum]
  ring

/-- Where the first derivatives of the g_μν vanish: the {μν, σ}, the first derivatives of the g^{μν} and of lg √−g. -/
theorem flat_zero (h0 : ∀ a b c, pd (fun w => g w a b) c y = 0) :
    (∀ μ ν σ, chr g μ ν σ y = 0) ∧ (∀ c μ ν, gd g c y μ ν = 0) ∧ ∀ a, pd (lgs g) a y = 0 := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hG : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) y := fun a b => (C2at hU hC2 hy a b).differentiableAt two_ne_zero
  have hc : ∀ μ ν σ, chr g μ ν σ y = 0 := fun μ ν σ => by simp [chr, br, h0]
  refine ⟨hc, fun c μ ν => ?_, fun a => ?_⟩
  · simp [gd, pd_inv hU hy hG hdet, h0]
  · rw [← contr_eq hU (C1_of_C2 hU hC2) hs hd hy a]; simp [hc]

end Field

/-- A field of class C³ is a field of class C². -/
theorem fld_two {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 3 g U) : Fld 2 g U :=
  ⟨hg.1, fun μ ν => (hg.2.1 μ ν).of_le (by norm_num), hg.2.2⟩

section Field3

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 3 g U) {y : Pt} (hy : y ∈ U)
include hg hy

/-- The g_μν of a field of class C³ are of class C³ at each point of U. -/
theorem C3at (a b : Fin 4) : ContDiffAt ℝ 3 (fun z => g z a b) y := (hg.2.1 a b).contDiffAt (hg.1.mem_nhds hy)

/-- The remainder vanishes with its first derivatives where the first derivatives of the g_μν vanish. -/
theorem rem_flat (h0 : ∀ a b c, pd (fun w => g w a b) c y = 0) : Flat1 (Rem g) y := by
  obtain ⟨hU, hC2, hs, hd⟩ := fld_two hg
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  obtain ⟨z1, z2, z3⟩ := flat_zero hU hC2 hs hd hy h0
  have hc : ∀ μ ν σ, DifferentiableAt ℝ (chr g μ ν σ) y := fun μ ν σ =>
    (chr_Cn (n := 1) (k := 2) (by norm_num) (C2at hU hC2 hy) (hdet y hy) μ ν σ).differentiableAt one_ne_zero
  have hl : ∀ ρ, DifferentiableAt ℝ (pd (lgs g) ρ) y := fun ρ =>
    differentiableAt_pd (lgs_C2 (fun a b => C2at hU hC2 hy a b) (hd y hy)) ρ
  exact Flat1.sum fun μ => Flat1.sum fun ν => Flat1.sub
    (Flat1.mul_left (inv_d hU hC2 hdet hy μ ν) (Flat1.sub
      (Flat1.sum fun l => Flat1.sum fun ρ => Flat1.prod (hc μ l ρ) (hc ρ ν l) (z1 μ l ρ) (z1 ρ ν l))
      (Flat1.sum fun ρ => Flat1.prod (hc μ ν ρ) (hl ρ) (z1 μ ν ρ) (z3 ρ))))
    (Flat1.sum fun α => Flat1.prod (Γ_d hU hC2 hdet hy μ ν α) (gd_d hU hC2 hdet hy α μ ν) (by simp [Γ, z1]) (z2 α μ ν))

/-- `scal_split` on a neighbourhood of the point. -/
theorem scal_ev : scal g (ricci g) =ᶠ[𝓝 y]
    fun z => ∑ α, pd (conG g α) α z + ∑ μ, ∑ ν, (g z)⁻¹ μ ν * pd2 (lgs g) μ ν z + Rem g z := by
  obtain ⟨hU, hC2, hs, hd⟩ := fld_two hg
  filter_upwards [hU.mem_nhds hy] with z hz using scal_split hU hC2 hs hd hz

/-- (i) in one chart: where the first derivatives of the g_μν vanish, G and its first derivatives. -/
theorem scal_jet (h0 : ∀ a b c, pd (fun w => g w a b) c y = 0) :
    scal g (ricci g) y = ∑ α, pd (conG g α) α y + ∑ μ, ∑ ν, (g y)⁻¹ μ ν * pd2 (lgs g) μ ν y ∧
    DifferentiableAt ℝ (scal g (ricci g)) y ∧
    ∀ c, pd (scal g (ricci g)) c y = ∑ α, pd2 (conG g α) α c y + ∑ μ, ∑ ν, (g y)⁻¹ μ ν * pd3 (lgs g) μ ν c y := by
  obtain ⟨hU, hC2, hs, hd⟩ := fld_two hg
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  obtain ⟨z1, z2, z3⟩ := flat_zero hU hC2 hs hd hy h0
  obtain ⟨r1, r2, r3⟩ := rem_flat hg hy h0
  have D1 : ∀ α, DifferentiableAt ℝ (pd (conG g α) α) y := fun α =>
    differentiableAt_pd (conG_Cn (n := 2) (k := 3) (by norm_num) (C3at hg hy) (hdet y hy) α) α
  have D2 : ∀ μ ν, DifferentiableAt ℝ (pd2 (lgs g) μ ν) y := fun μ ν =>
    differentiableAt_pd (contDiffAt_pd (lgs_C2 (n := 3) (C3at hg hy) (hd y hy)) (by norm_num) μ) ν
  have D3 : ∀ μ ν, DifferentiableAt ℝ (fun z => (g z)⁻¹ μ ν * pd2 (lgs g) μ ν z) y := fun μ ν =>
    (inv_d hU hC2 hdet hy μ ν).fun_mul (D2 μ ν)
  have DA : DifferentiableAt ℝ (fun z => ∑ α, pd (conG g α) α z) y := DifferentiableAt.fun_sum fun α _ => D1 α
  have DB : DifferentiableAt ℝ (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * pd2 (lgs g) μ ν z) y :=
    DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ => D3 μ ν
  have e1 : ∀ μ ν c, pd (fun z => (g z)⁻¹ μ ν * pd2 (lgs g) μ ν z) c y = (g y)⁻¹ μ ν * pd3 (lgs g) μ ν c y := fun μ ν c => by
    have := z2 c μ ν
    rw [gd] at this
    rw [pd_mul (inv_d hU hC2 hdet hy μ ν) (D2 μ ν), this, mul_zero, add_zero, pd3]
  have DS : DifferentiableAt ℝ (fun z => ∑ α, pd (conG g α) α z + ∑ μ, ∑ ν, (g z)⁻¹ μ ν * pd2 (lgs g) μ ν z + Rem g z) y :=
    (DA.fun_add DB).fun_add r1
  refine ⟨by rw [scal_split hU hC2 hs hd hy, r2, add_zero], DS.congr_of_eventuallyEq (scal_ev hg hy), fun c => ?_⟩
  rw [pd_eq_of_eventuallyEq (scal_ev hg hy) c, pd_add (DA.fun_add DB) r1, pd_add DA DB, r3, add_zero, pd_sum D1, pd_sum2 D3]
  simp only [e1]
  rfl

end Field3

/-! ## The third derivatives at a point with g_μν = diag(−1, −1, −1, 1) and vanishing first derivatives -/

/-- The third derivatives of the g_μν. -/
noncomputable def Dg3 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun i j k l m => pd3 (fun z => g z i j) k l m y

/-- The second derivatives of [μν, α] in the third derivatives of the g_μν. -/
theorem pd2_br {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hg : ∀ a b, ContDiffAt ℝ 3 (fun z => g z a b) y)
    (μ ν α c d : Fin 4) :
    pd2 (br g μ ν α) c d y = 1 / 2 * (Dg3 g y μ α ν c d + Dg3 g y ν α μ c d - Dg3 g y μ ν α c d) := by
  have hev : pd (br g μ ν α) c =ᶠ[𝓝 y] fun z => 1 / 2 * (pd2 (fun y => g y μ α) ν c z + pd2 (fun y => g y ν α) μ c z
      - pd2 (fun y => g y μ ν) α c z) := by
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b => (hg a b).eventually (by simp)] with z hz
    exact pd_br (fun a b => (hz a b).of_le (by norm_num)) μ ν α c
  have hD : ∀ a b k l, DifferentiableAt ℝ (pd2 (fun y => g y a b) k l) y := fun a b k l =>
    differentiableAt_pd (contDiffAt_pd (hg a b) (by norm_num) k) l
  rw [pd2, pd_eq_of_eventuallyEq hev d, pd_const_mul (((hD _ _ _ _).fun_add (hD _ _ _ _)).fun_sub (hD _ _ _ _)),
    pd_sub ((hD _ _ _ _).fun_add (hD _ _ _ _)) (hD _ _ _ _), pd_add (hD _ _ _ _) (hD _ _ _ _)]
  rfl

/-- At a point with g_μν = diag(−1, −1, −1, 1) and vanishing first derivatives: the third derivatives of lg √−g and the second
derivatives of Σ_μν g^{μν} Γ^α_μν, in the third derivatives of the g_μν. -/
theorem flat_third {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 3 g U) {y : Pt} (hy : y ∈ U)
    (hη : g y = diagonal sg) (h0 : ∀ a b c, pd (fun w => g w a b) c y = 0) :
    (∀ i m n, pd3 (lgs g) i m n y = 1 / 2 * ∑ l, sg l * Dg3 g y l l i m n) ∧
    ∀ α c d, pd2 (conG g α) c d y = -(sg α * ∑ μ, sg μ * (Dg3 g y μ α μ c d - Dg3 g y μ μ α c d / 2)) := by
  obtain ⟨hU, hC2, hs, hd⟩ := fld_two hg
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hi : (g y)⁻¹ = diagonal sg := by rw [hη, inv_eta]
  obtain ⟨z1, z2, -⟩ := flat_zero hU hC2 hs hd hy h0
  have hinv2 : ∀ a b, ContDiffAt ℝ 2 (fun z => (g z)⁻¹ a b) y := fun a b => inv_C2 hU hC2 hdet hy a b
  have hbr2 : ∀ μ ν α, ContDiffAt ℝ 2 (br g μ ν α) y := br_Cn (by norm_num) (C3at hg hy)
  have hbr0 : ∀ μ ν α, br g μ ν α y = 0 := fun μ ν α => by simp [br, h0]
  have hchr : ∀ μ ν σ c d, pd2 (chr g μ ν σ) c d y
      = sg σ * (1 / 2 * (Dg3 g y μ σ ν c d + Dg3 g y ν σ μ c d - Dg3 g y μ ν σ c d)) := fun μ ν σ c d => by
    show pd2 (fun z => ∑ α, (g z)⁻¹ σ α * br g μ ν α z) c d y = _
    rw [pd2_sum4 fun α => (hinv2 σ α).mul (hbr2 μ ν α)]
    simp only [pd2_mul_stat (hinv2 σ _) (hbr2 μ ν _) (fun c => z2 c σ _) (hbr0 μ ν _), hi, pd2_br (C3at hg hy)]
    exact diag_l _ σ
  have hchr2 : ∀ μ ν σ, ContDiffAt ℝ 2 (chr g μ ν σ) y := chr_Cn (by norm_num) (C3at hg hy) (hdet y hy)
  refine ⟨fun i m n => ?_, fun α c d => ?_⟩
  · have e : pd (lgs g) i =ᶠ[𝓝 y] fun z => ∑ l, chr g i l l z := by
      filter_upwards [hU.mem_nhds hy] with z hz using (contr_eq hU (C1_of_C2 hU hC2) hs hd hz i).symm
    show pd2 (pd (lgs g) i) m n y = _
    rw [pd2_congr e m n, pd2_sum4 fun l => hchr2 i l l, mul_sum]
    exact sum_congr rfl fun l _ => by rw [hchr]; ring
  · have hΓ2 : ∀ μ ν, ContDiffAt ℝ 2 (Γ g μ ν α) y := fun μ ν => (hchr2 μ ν α).neg
    have hΓ : ∀ μ ν, pd2 (Γ g μ ν α) c d y = -pd2 (chr g μ ν α) c d y := fun μ ν => pd2_neg _ c d y
    show pd2 (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * Γ g μ ν α z) c d y = _
    rw [pd2_sum4 fun μ => ContDiffAt.sum fun ν _ => (hinv2 μ ν).mul (hΓ2 μ ν)]
    simp only [pd2_sum4 fun ν => (hinv2 _ ν).mul (hΓ2 _ ν),
      pd2_mul_stat (hinv2 _ _) (hΓ2 _ _) (fun c => z2 c _ _) (by simp [Γ, z1]), hi, hΓ, hchr, diag_l]
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun μ _ => by ring

/-! ## The determinant and lg √−g to the third order -/

/-- Where the first and second derivatives of lg √−g vanish, the third derivatives of det g vanish with those of lg √−g. -/
theorem det_third_of_lgs {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hg : ∀ a b, ContDiffAt ℝ 3 (fun y => g y a b) x)
    (hd : (g x).det < 0) (h1 : ∀ a, pd (lgs g) a x = 0) (h2 : ∀ a b, pd2 (lgs g) a b x = 0)
    (h3 : ∀ a b c, pd3 (lgs g) a b c x = 0) (a b c : Fin 4) : pd3 (fun y => (g y).det) a b c x = 0 := by
  have hdet : ContDiffAt ℝ 3 (fun y => (g y).det) x := contDiffAt_det hg
  have e : (fun y => (g y).det) =ᶠ[𝓝 x] fun z => -Real.exp (2 * lgs g z) := by
    filter_upwards [hdet.continuousAt.eventually_lt continuousAt_const hd] with z hz
    have hpos : 0 < -(g z).det := neg_pos.2 hz
    rw [lgs, Real.log_sqrt hpos.le, show 2 * (Real.log (-(g z).det) / 2) = Real.log (-(g z).det) by ring, Real.exp_log hpos]
    ring
  have hF : ContDiff ℝ 3 fun s : ℝ => -Real.exp (2 * s) := by fun_prop
  rw [pd3_congr e a b c, pd3_scomp (F := fun s => -Real.exp (2 * s)) (lgs_C2 hg hd) hF.contDiffAt h1 h2, h3, mul_zero]

/-- Where the first and second derivatives of det g vanish, the third derivatives of lg √−g vanish with those of det g. -/
theorem lgs_third_of_det {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hg : ∀ a b, ContDiffAt ℝ 3 (fun y => g y a b) x)
    (hd : (g x).det < 0) (h1 : ∀ a, pd (fun y => (g y).det) a x = 0) (h2 : ∀ a b, pd2 (fun y => (g y).det) a b x = 0)
    (h3 : ∀ a b c, pd3 (fun y => (g y).det) a b c x = 0) (a b c : Fin 4) : pd3 (lgs g) a b c x = 0 := by
  have hpos : 0 < -(g x).det := neg_pos.2 hd
  have hF : ContDiffAt ℝ 3 (fun s : ℝ => Real.log (Real.sqrt (-s))) ((g x).det) :=
    ((contDiffAt_id.neg).sqrt hpos.ne').log (Real.sqrt_pos.2 hpos).ne'
  show pd3 (fun z => (fun s : ℝ => Real.log (Real.sqrt (-s))) ((g z).det)) a b c x = 0
  rw [pd3_scomp (contDiffAt_det hg) hF h1 h2, h3, mul_zero]

/-! ## The substitution of the fourth degree -/

/-- The forms of the third degree of the substitution, ⅙ Σ C_{a,cjkl} z_j z_k z_l. -/
noncomputable def Cq (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a c : Fin 4) (z : Pt) : ℝ :=
  1 / 3 * ∑ j, z j * Pq (C a) c j z

/-- `x_a = p_a + z_a + (1/24) ε_a Σ C_{a,bcdf} z_b z_c z_d z_f`. -/
noncomputable def qrt (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (p z : Pt) : Pt := fun a =>
  p a + z a + sg a / 4 * ∑ j, z j * Cq C a j z

/-- The forms of the third degree are smooth. -/
theorem Cq_cd (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {n : WithTop ℕ∞} (a c : Fin 4) : ContDiff ℝ n (Cq C a c) :=
  contDiff_const.mul (ContDiff.sum fun j _ => (coord_contDiff j).mul (Pq_cd (C a) c j))

/-- The forms of the third degree are differentiable. -/
theorem Cq_d (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a c : Fin 4) (z : Pt) : DifferentiableAt ℝ (Cq C a c) z :=
  (Cq_cd (n := 1) C a c).differentiable one_ne_zero z

/-- The components of the substitution of the fourth degree are smooth. -/
theorem qrt_cd (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (p : Pt) {n : WithTop ℕ∞} (a : Fin 4) :
    ContDiff ℝ n fun z => qrt C p z a :=
  (contDiff_const.add (coord_contDiff a)).add
    (contDiff_const.mul (ContDiff.sum fun j _ => (coord_contDiff j).mul (Cq_cd C a j)))

/-- The substitution of the fourth degree is smooth. -/
theorem qrt_contDiff (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (p : Pt) {n : WithTop ℕ∞} : ContDiff ℝ n (qrt C p) :=
  contDiff_pi.2 fun a => qrt_cd C p a

/-- The substitution of the fourth degree takes x' = 0 to the point p. -/
theorem qrt_zero (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (p : Pt) : qrt C p 0 = p := by funext a; simp [qrt]

/-- The chain rule for the first derivatives. -/
theorem pd_chain {h : Pt → ℝ} {φ : Pt → Pt} {z : Pt} (hφ : DifferentiableAt ℝ φ z) (hh : DifferentiableAt ℝ h (φ z)) (c : Fin 4) :
    pd (fun w => h (φ w)) c z = ∑ a, jac φ z a c * pd h a (φ z) :=
  EinsteinFormal.Core.pderiv_comp_map φ h c z hφ hh

section Quartic

variable {C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hC : Sy4 C)
include hC

/-- The first derivatives of the forms of the third degree are the quadratic forms ½ Σ C_{a,cjkl} z_k z_l. -/
theorem pd_Cq (a c j : Fin 4) (z : Pt) : pd (Cq C a c) j z = Pq (C a) c j z := by
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun x : Pt => x i) z := fun i => by fun_prop
  have hs : ∀ i, DifferentiableAt ℝ (fun x : Pt => x i * Pq (C a) c i x) z := fun i => (hd i).fun_mul (Pq_d (C a) c i z)
  unfold Cq
  rw [pd_const_mul (DifferentiableAt.fun_sum fun i _ => hs i), pd_sum hs]
  simp only [pd_mul (hd _) (Pq_d (C a) c _ z), pd_Pq (hC.2.2 a), Einstein1915.Nov18.pd_coord, sum_add_distrib, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ite_true]
  have : ∑ i, z i * ∑ l, C a c i j l * z l = 2 * Pq (C a) c j z := by
    simp only [Pq, mul_sum, zero_add]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [hC.2.1 a c i j l]; ring
  rw [this]; ring

/-- Euler's relation for Σ_j z_j (⅙ Σ C_{a,jklm} z_k z_l z_m): its derivative by z_c is four times the form with first index c. -/
theorem pd_zCq (a c : Fin 4) (z : Pt) : pd (fun x : Pt => ∑ j, x j * Cq C a j x) c z = 4 * Cq C a c z := by
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun x : Pt => x i) z := fun i => by fun_prop
  rw [pd_sum fun j => (hd j).fun_mul (Cq_d C a j z)]
  simp only [pd_mul (hd _) (Cq_d C a _ z), pd_Cq hC, Einstein1915.Nov18.pd_coord, sum_add_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  have : ∑ j, z j * Pq (C a) j c z = 3 * Cq C a c z := by
    have e : ∀ j, Pq (C a) j c z = Pq (C a) c j z := fun j => by simp only [Pq, hC.1 a j c]
    simp only [e, Cq]; ring
  rw [this]; ring

/-- ∂x_a/∂x'_c = δ_ac + ε_a (⅙ Σ C_{a,cjkl} x'_j x'_k x'_l) for the substitution of the fourth degree. -/
theorem jac_qrt (p z : Pt) (a c : Fin 4) : jac (qrt C p) z a c = (if a = c then 1 else 0) + sg a * Cq C a c z := by
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun x : Pt => x i) z := fun i => by fun_prop
  have hs : DifferentiableAt ℝ (fun x : Pt => ∑ j, x j * Cq C a j x) z :=
    DifferentiableAt.fun_sum fun j _ => (hd j).fun_mul (Cq_d C a j z)
  show pd (fun z => qrt C p z a) c z = _
  unfold qrt
  rw [pd_add ((differentiableAt_const _).fun_add (hd a)) (hs.const_mul _), pd_add (differentiableAt_const _) (hd a), pd_const,
    Einstein1915.Nov18.pd_coord, pd_const_mul hs, pd_zCq hC]
  ring

/-- ∂x_a/∂x'_c = δ_ac at x' = 0. -/
theorem jac_qrt_zero (p : Pt) : jac (qrt C p) 0 = 1 := by
  ext a c; rw [jac_qrt hC, Matrix.one_apply]; simp [Cq, Pq]

/-- The forms of the third degree at 0: they vanish with their first and second derivatives, and their third derivatives are
the coefficients. -/
theorem Cq_jet (a c : Fin 4) : Cq C a c 0 = 0 ∧ (∀ j, pd (Cq C a c) j 0 = 0) ∧ (∀ j k, pd2 (Cq C a c) j k 0 = 0) ∧
    ∀ j k l, pd3 (Cq C a c) j k l 0 = C a c j k l := by
  have h1 : ∀ j, pd (Cq C a c) j = Pq (C a) c j := fun j => funext (pd_Cq hC a c j)
  have h2 : ∀ j k, pd2 (Cq C a c) j k = fun z => ∑ l, C a c j k l * z l := fun j k => by
    funext z; rw [pd2, h1]; exact pd_Pq (hC.2.2 a) c j k z
  refine ⟨by simp [Cq, Pq], fun j => by rw [h1]; simp [Pq], fun j k => by rw [h2]; simp, fun j k l => ?_⟩
  rw [pd3, h2, pd_sum fun i => by fun_prop]
  have : ∀ i, pd (fun x : Pt => C a c j k i * x i) l 0 = C a c j k i * if i = l then 1 else 0 := fun i => by
    rw [pd_const_mul (by fun_prop), Einstein1915.Nov18.pd_coord]
  simp [this]

variable {p : Pt}

omit hC in
/-- h(x(x')) is of class C^n at x' = 0 where h is of class C^n at p. -/
theorem comp_cd {f : Pt → ℝ} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f p) : ContDiffAt ℝ n (fun z => f (qrt C p z)) 0 :=
  ContDiffAt.comp (0 : Pt) (by rwa [qrt_zero]) (qrt_contDiff C p).contDiffAt

/-- The chain rule for the substitution of the fourth degree. -/
theorem qrt_pd {h : Pt → ℝ} {z : Pt} (hh : DifferentiableAt ℝ h (qrt C p z)) (c : Fin 4) :
    pd (fun w => h (qrt C p w)) c z = pd h c (qrt C p z) + ∑ a, sg a * pd h a (qrt C p z) * Cq C a c z := by
  rw [pd_chain ((qrt_contDiff (n := 1) C p).differentiable one_ne_zero z) hh]
  simp only [jac_qrt hC, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  congr 1
  exact sum_congr rfl fun a _ => by ring

/-- The chain rule for the substitution of the fourth degree, on a neighbourhood of x' = 0. -/
theorem comp_ev {h : Pt → ℝ} (hh : ContDiffAt ℝ 1 h p) (c : Fin 4) : pd (fun w => h (qrt C p w)) c =ᶠ[𝓝 0]
    fun z => pd h c (qrt C p z) + ∑ a, sg a * pd h a (qrt C p z) * Cq C a c z := by
  have hc : ContinuousAt (qrt C p) 0 := (qrt_contDiff (n := 0) C p).continuous.continuousAt
  have hev : ∀ᶠ w in 𝓝 (qrt C p 0), DifferentiableAt ℝ h w := by
    rw [qrt_zero]
    filter_upwards [hh.eventually (by simp)] with w hw using hw.differentiableAt one_ne_zero
  filter_upwards [hc.eventually hev] with z hz using qrt_pd hC hz c

/-- The first, second and third derivatives of h(x(z)) at z = 0 are those of h at p. -/
theorem comp_pd1 {h : Pt → ℝ} (hh : DifferentiableAt ℝ h p) (c : Fin 4) : pd (fun w => h (qrt C p w)) c 0 = pd h c p := by
  rw [qrt_pd hC (by rwa [qrt_zero]) c, qrt_zero]
  simp [(Cq_jet hC _ _).1]

/-- The second derivatives of h(x(x')) at x' = 0 are those of h at p. -/
theorem comp_pd2 {h : Pt → ℝ} (hh : ContDiffAt ℝ 2 h p) (c d : Fin 4) :
    pd2 (fun w => h (qrt C p w)) c d 0 = pd2 h c d p := by
  have hf : ∀ a, DifferentiableAt ℝ (fun z => sg a * pd h a (qrt C p z)) 0 := fun a =>
    ((comp_cd (contDiffAt_pd hh (m := 1) (by norm_num) a)).differentiableAt one_ne_zero).const_mul _
  have hc : DifferentiableAt ℝ (fun z => pd h c (qrt C p z)) 0 :=
    (comp_cd (contDiffAt_pd hh (m := 1) (by norm_num) c)).differentiableAt one_ne_zero
  rw [pd2, pd_eq_of_eventuallyEq (comp_ev hC (hh.of_le (by norm_num)) c) d,
    pd_add hc (DifferentiableAt.fun_sum fun a _ => (hf a).fun_mul (Cq_d C a c 0)),
    comp_pd1 hC (differentiableAt_pd hh c) d, pd_sum fun a => (hf a).fun_mul (Cq_d C a c 0)]
  simp only [pd_mul (hf _) (Cq_d C _ c 0), (Cq_jet hC _ _).1, (Cq_jet hC _ _).2.1, mul_zero, zero_mul, add_zero, sum_const_zero]
  rfl

/-- The third derivatives of h(x(x')) at x' = 0 are those of h at p. -/
theorem comp_pd3 {h : Pt → ℝ} (hh : ContDiffAt ℝ 3 h p) (c d e : Fin 4) :
    pd3 (fun w => h (qrt C p w)) c d e 0 = pd3 h c d e p := by
  have hf : ∀ a, ContDiffAt ℝ 2 (fun z => sg a * pd h a (qrt C p z)) 0 := fun a =>
    contDiffAt_const.mul (comp_cd (contDiffAt_pd hh (by norm_num) a))
  have hc : ContDiffAt ℝ 2 (fun z => pd h c (qrt C p z)) 0 := comp_cd (contDiffAt_pd hh (by norm_num) c)
  show pd2 (pd _ c) d e 0 = _
  rw [pd2_congr (comp_ev hC (hh.of_le (by norm_num)) c) d e,
    pd2_add2 hc (ContDiffAt.sum fun a _ => (hf a).mul (Cq_cd C a c).contDiffAt),
    comp_pd2 hC (contDiffAt_pd hh (by norm_num) c) d e, pd2_sum4 fun a => (hf a).mul (Cq_cd C a c).contDiffAt]
  simp only [(pd2_mul_flat (hf _) (Cq_cd C _ c).contDiffAt (Cq_jet hC _ _).1 (Cq_jet hC _ _).2.1).2, (Cq_jet hC _ _).2.2.1,
    mul_zero, sum_const_zero, add_zero]
  rfl

end Quartic

/-! ## The g_μν after the substitution -/

/-- A sum of products whose second factors vanish with their first and second derivatives: the derivatives to the third order. -/
theorem sum_mul_flat {F W : Fin 4 → Pt → ℝ} {y : Pt} (hF : ∀ i, ContDiffAt ℝ 3 (F i) y) (hW : ∀ i, ContDiffAt ℝ 3 (W i) y)
    (w0 : ∀ i, W i y = 0) (w1 : ∀ i c, pd (W i) c y = 0) (w2 : ∀ i c d, pd2 (W i) c d y = 0) :
    ContDiffAt ℝ 3 (fun z => ∑ i, F i z * W i z) y ∧ (∀ c, pd (fun z => ∑ i, F i z * W i z) c y = 0) ∧
    (∀ c d, pd2 (fun z => ∑ i, F i z * W i z) c d y = 0) ∧
    ∀ a b c, pd3 (fun z => ∑ i, F i z * W i z) a b c y = ∑ i, F i y * pd3 (W i) a b c y := by
  have hm : ∀ i, ContDiffAt ℝ 3 (fun z => F i z * W i z) y := fun i => (hF i).mul (hW i)
  have j := fun i => pd3_mul_flat (hF i) (hW i) (w0 i) (w1 i) (w2 i)
  refine ⟨ContDiffAt.sum fun i _ => hm i, fun c => ?_, fun c d => ?_, fun a b c => ?_⟩
  · rw [pd_sum fun i => (hm i).differentiableAt (by norm_num)]; exact sum_eq_zero fun i _ => (j i).1 c
  · rw [pd2_sum4 fun i => (hm i).of_le (by norm_num)]; exact sum_eq_zero fun i _ => (j i).2.1 c d
  · rw [pd3_sum4 hm]; exact sum_congr rfl fun i _ => (j i).2.2 a b c

/-- The g'_μν of a field of class C³ in new coordinates of class C⁴ with det ∂x/∂x' ≠ 0 are a field of class C³. -/
theorem gpull_fld3 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U V : Set Pt} {φ : Pt → Pt} (hg : Fld 3 g U) (hV : IsOpen V)
    (hm : ∀ y ∈ V, φ y ∈ U) (hφ : ∀ i, ContDiffOn ℝ 4 (fun z => φ z i) V) (hJ : ∀ y ∈ V, (jac φ y).det ≠ 0) :
    Fld 3 (gpull g φ) V :=
  ⟨hV, fun μ ν y hy => (gpull_Cn (n := 3) (k := 4) (by norm_num) (fun a => (hφ a).contDiffAt (hV.mem_nhds hy))
      (fun a b => (hg.2.1 a b).contDiffAt (hg.1.mem_nhds (hm y hy))) μ ν).contDiffWithinAt,
    (gpull_fld (fld_two hg) hV hm (fun i => (hφ i).of_le (by norm_num)) hJ).2.2⟩

/-- The g_μν after x = p + x' + (1/24) ε C x'x'x'x': the values and the first and second derivatives at x' = 0 are those at p,
the third derivatives change by Σ_a ε_a g_am C_{a,ijkl} + Σ_b ε_b g_ib C_{b,mjkl}. -/
theorem gpull_qrt_jet {C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hC : Sy4 C) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Pt} (hg : Fld 3 g U) {p : Pt} (hp : p ∈ U) :
    gpull g (qrt C p) 0 = g p ∧ (∀ i m c, pd (fun z => gpull g (qrt C p) z i m) c 0 = pd (fun z => g z i m) c p) ∧
    (∀ i m c d, pd2 (fun z => gpull g (qrt C p) z i m) c d 0 = pd2 (fun z => g z i m) c d p) ∧
    ∀ i m j k l, Dg3 (gpull g (qrt C p)) 0 i m j k l
      = Dg3 g p i m j k l + ∑ a, sg a * g p a m * C a i j k l + ∑ b, sg b * g p i b * C b m j k l := by
  have hG : ∀ a b, ContDiffAt ℝ 3 (fun z => g (qrt C p z) a b) 0 := fun a b => comp_cd (C3at hg hp a b)
  have hJ : ∀ a i, ContDiffAt ℝ 3 (fun z => jac (qrt C p) z a i) 0 := fun a i => by
    have : (fun z => jac (qrt C p) z a i) = fun z => (if a = i then 1 else 0) + sg a * Cq C a i z :=
      funext fun z => jac_qrt hC p z a i
    rw [this]; exact (contDiff_const.add (contDiff_const.mul (Cq_cd C a i))).contDiffAt
  have hT : ∀ a i, ContDiffAt ℝ 3 (Cq C a i) 0 := fun a i => (Cq_cd C a i).contDiffAt
  have dec : ∀ i m, (fun z => gpull g (qrt C p) z i m) = fun z => g (qrt C p z) i m
      + ∑ a, (sg a * g (qrt C p z) a m) * Cq C a i z
      + ∑ b, (sg b * ∑ a, jac (qrt C p) z a i * g (qrt C p z) a b) * Cq C b m z := fun i m => by
    funext z
    have e1 : ∑ a, jac (qrt C p) z a i * g (qrt C p z) a m
        = g (qrt C p z) i m + ∑ a, (sg a * g (qrt C p z) a m) * Cq C a i z := by
      simp only [jac_qrt hC, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      congr 1
      exact sum_congr rfl fun a _ => by ring
    have e2 : ∀ b, (∑ a, jac (qrt C p) z a i * g (qrt C p z) a b) * jac (qrt C p) z b m
        = (if b = m then ∑ a, jac (qrt C p) z a i * g (qrt C p z) a b else 0)
          + (sg b * ∑ a, jac (qrt C p) z a i * g (qrt C p z) a b) * Cq C b m z := fun b => by
      rw [jac_qrt hC p z b m]; split_ifs <;> ring
    rw [gpull_apply]
    simp only [e2, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [e1]
  have S1 := fun i m => sum_mul_flat (F := fun a z => sg a * g (qrt C p z) a m) (W := fun a => Cq C a i)
    (fun a => contDiffAt_const.mul (hG a m)) (fun a => hT a i) (fun a => (Cq_jet hC a i).1) (fun a => (Cq_jet hC a i).2.1)
    (fun a => (Cq_jet hC a i).2.2.1)
  have S2 := fun i m => sum_mul_flat (F := fun b z => sg b * ∑ a, jac (qrt C p) z a i * g (qrt C p z) a b)
    (W := fun b => Cq C b m) (fun b => contDiffAt_const.mul (ContDiffAt.sum fun a _ => (hJ a i).mul (hG a b)))
    (fun b => hT b m) (fun b => (Cq_jet hC b m).1) (fun b => (Cq_jet hC b m).2.1) (fun b => (Cq_jet hC b m).2.2.1)
  refine ⟨?_, fun i m c => ?_, fun i m c d => ?_, fun i m j k l => ?_⟩
  · rw [gpull, jac_qrt_zero hC, qrt_zero]; simp
  · rw [dec, pd_add (((hG i m).add (S1 i m).1).differentiableAt (by norm_num)) ((S2 i m).1.differentiableAt (by norm_num)),
      pd_add ((hG i m).differentiableAt (by norm_num)) ((S1 i m).1.differentiableAt (by norm_num)), (S1 i m).2.1, (S2 i m).2.1,
      add_zero, add_zero]
    exact comp_pd1 hC ((C3at hg hp i m).differentiableAt (by norm_num)) c
  · rw [dec, pd2_add2 (((hG i m).add (S1 i m).1).of_le (by norm_num)) ((S2 i m).1.of_le (by norm_num)),
      pd2_add2 ((hG i m).of_le (by norm_num)) ((S1 i m).1.of_le (by norm_num)), (S1 i m).2.2.1, (S2 i m).2.2.1, add_zero,
      add_zero]
    exact comp_pd2 hC ((C3at hg hp i m).of_le (by norm_num)) c d
  · show pd3 (fun z => gpull g (qrt C p) z i m) j k l 0 = _
    rw [dec, pd3_add2 ((hG i m).add (S1 i m).1) (S2 i m).1, pd3_add2 (hG i m) (S1 i m).1, (S1 i m).2.2.2, (S2 i m).2.2.2,
      comp_pd3 hC (C3at hg hp i m)]
    simp only [(Cq_jet hC _ _).2.2.2, qrt_zero, jac_qrt_zero hC, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
    rfl

/-! ## `CoordThird` -/

/-- ε_i = ±1. -/
theorem sg_pm (i : Fin 4) : sg i = 1 ∨ sg i = -1 := by fin_cases i <;> simp [sg]

/-- G is differentiable for g_μν of class C³. -/
theorem scal_diff {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 3 g U) {y : Pt} (hy : y ∈ U) :
    DifferentiableAt ℝ (scal g (ricci g)) y := by
  obtain ⟨hU, hC2, hs, hd⟩ := fld_two hg
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hc : ∀ μ ν σ, DifferentiableAt ℝ (chr g μ ν σ) y := fun μ ν σ =>
    (chr_Cn (n := 1) (k := 2) (by norm_num) (C2at hU hC2 hy) (hdet y hy) μ ν σ).differentiableAt one_ne_zero
  have hl : ∀ ρ, DifferentiableAt ℝ (pd (lgs g) ρ) y := fun ρ =>
    differentiableAt_pd (lgs_C2 (fun a b => C2at hU hC2 hy a b) (hd y hy)) ρ
  have D1 : ∀ α, DifferentiableAt ℝ (pd (conG g α) α) y := fun α =>
    differentiableAt_pd (conG_Cn (n := 2) (k := 3) (by norm_num) (C3at hg hy) (hdet y hy) α) α
  have D2 : ∀ μ ν, DifferentiableAt ℝ (pd2 (lgs g) μ ν) y := fun μ ν =>
    differentiableAt_pd (contDiffAt_pd (lgs_C2 (n := 3) (C3at hg hy) (hd y hy)) (by norm_num) μ) ν
  have DR : DifferentiableAt ℝ (Rem g) y :=
    DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ => ((inv_d hU hC2 hdet hy μ ν).fun_mul
      ((DifferentiableAt.fun_sum fun l _ => DifferentiableAt.fun_sum fun ρ _ => (hc μ l ρ).fun_mul (hc ρ ν l)).fun_sub
        (DifferentiableAt.fun_sum fun ρ _ => (hc μ ν ρ).fun_mul (hl ρ)))).fun_sub
      (DifferentiableAt.fun_sum fun α _ => (Γ_d hU hC2 hdet hy μ ν α).fun_mul (gd_d hU hC2 hdet hy α μ ν))
  have DS : DifferentiableAt ℝ (fun z => ∑ α, pd (conG g α) α z + ∑ μ, ∑ ν, (g z)⁻¹ μ ν * pd2 (lgs g) μ ν z + Rem g z) y :=
    ((DifferentiableAt.fun_sum fun α _ => D1 α).fun_add (DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      (inv_d hU hC2 hdet hy μ ν).fun_mul (D2 μ ν))).fun_add DR
  exact DS.congr_of_eventuallyEq (scal_ev hg hy)

/-- G in the new coordinates is G at the corresponding point. -/
theorem scal_gpull3 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U V : Set Pt} {φ : Pt → Pt} (hg : Fld 3 g U) (hV : IsOpen V)
    (hm : ∀ y ∈ V, φ y ∈ U) (hφ : ∀ i, ContDiffOn ℝ 4 (fun z => φ z i) V) (hJ : ∀ y ∈ V, (jac φ y).det ≠ 0) {y : Pt}
    (hy : y ∈ V) : scal (gpull g φ) (ricci (gpull g φ)) y = scal g (ricci g) (φ y) := by
  have hφ3 : ∀ i, ContDiffOn ℝ 3 (fun z => φ z i) V := fun i => (hφ i).of_le (by norm_num)
  have a := gsc_eq (gpull_fld (fld_two hg) hV hm hφ3 hJ) hy
  have b := gsc_gpull (fld_two hg) hV hm hφ3 hJ hy
  have c := gsc_eq (fld_two hg) (hm y hy)
  exact a.symm.trans (b.trans c)

/-- (i). -/
theorem scal_chart {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U V : Set Pt} {φ : Pt → Pt} (hg : Fld 3 g U) (hV : IsOpen V)
    (hm : ∀ y ∈ V, φ y ∈ U) (hφ : ∀ i, ContDiffOn ℝ 4 (fun z => φ z i) V) (hJ : ∀ y ∈ V, (jac φ y).det ≠ 0) {y₀ : Pt}
    (hy : y₀ ∈ V) (h0 : ∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) :
    scal g (ricci g) (φ y₀) = ∑ α, pd (conG (gpull g φ) α) α y₀
        + ∑ μ, ∑ ν, (gpull g φ y₀)⁻¹ μ ν * pd2 (lgdet (gpull g φ)) μ ν y₀
    ∧ ∀ c, pd (fun y => scal g (ricci g) (φ y)) c y₀ = ∑ α, pd2 (conG (gpull g φ) α) α c y₀
        + ∑ μ, ∑ ν, (gpull g φ y₀)⁻¹ μ ν * pd3 (lgdet (gpull g φ)) μ ν c y₀ := by
  obtain ⟨j1, -, j3⟩ := scal_jet (gpull_fld3 hg hV hm hφ hJ) hy h0
  have ev : (fun y => scal g (ricci g) (φ y)) =ᶠ[𝓝 y₀] scal (gpull g φ) (ricci (gpull g φ)) := by
    filter_upwards [hV.mem_nhds hy] with z hz using (scal_gpull3 hg hV hm hφ hJ hz).symm
  rw [lgdet_eq]
  exact ⟨by rw [← scal_gpull3 hg hV hm hφ hJ hy]; exact j1, fun c => by rw [pd_eq_of_eventuallyEq ev c]; exact j3 c⟩

/-- (ii), from the coefficients: for g_μν = diag(−1, −1, −1, 1) and ∂g_μν = 0 at x, the substitution `qrt` adds Σ_l ε_l C_{l,lμνc}
to the third derivatives of lg √−g and −ε_α Σ_j ε_j C_{α,jjcd} to the second derivatives of Σ_μν g^{μν} Γ^α_μν. -/
theorem qrt_coords {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 3 g U) {x : Pt} (hx : x ∈ U)
    (hη : g x = diagonal sg) (h0 : ∀ μ ν c, pd (fun y => g y μ ν) c x = 0)
    {C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hC : Sy4 C) :
    ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ 4 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧ jac φ y₀ = 1 ∧
      (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) ∧
      (∀ μ ν c d, pd2 (fun y => gpull g φ y μ ν) c d y₀ = pd2 (fun y => g y μ ν) c d x) ∧
      (∀ μ ν c, pd3 (lgdet (gpull g φ)) μ ν c y₀ = pd3 (lgdet g) μ ν c x + ∑ l, sg l * C l l μ ν c) ∧
      (∀ α c d, pd2 (conG (gpull g φ) α) c d y₀ = pd2 (conG g α) c d x - sg α * ∑ j, sg j * C α j j c d) := by
  have hj := jac_qrt_zero hC x
  have hdetc : Continuous fun z => (jac (qrt C x) z).det :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      ((qrt_cd (n := 1) C x i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hV : IsOpen {z | qrt C x z ∈ U ∧ (jac (qrt C x) z).det ≠ 0} :=
    (hg.1.preimage (qrt_contDiff (n := 0) C x).continuous).inter (isOpen_ne_fun hdetc continuous_const)
  have h0V : (0 : Pt) ∈ {z | qrt C x z ∈ U ∧ (jac (qrt C x) z).det ≠ 0} :=
    ⟨by rw [qrt_zero]; exact hx, by rw [hj, det_one]; exact one_ne_zero⟩
  have hg' : Fld 3 (gpull g (qrt C x)) {z | qrt C x z ∈ U ∧ (jac (qrt C x) z).det ≠ 0} :=
    gpull_fld3 hg hV (fun z hz => hz.1) (fun a => (qrt_cd C x a).contDiffOn) (fun z hz => hz.2)
  obtain ⟨b0, b1, b2, b3⟩ := gpull_qrt_jet hC hg hx
  have n1 : ∀ μ ν c, pd (fun y => gpull g (qrt C x) y μ ν) c 0 = 0 := fun μ ν c => (b1 μ ν c).trans (h0 μ ν c)
  obtain ⟨f1, f2⟩ := flat_third hg' h0V (b0.trans hη) n1
  obtain ⟨k1, k2⟩ := flat_third hg hx hη h0
  have e1 : ∀ m (X : Fin 4 → ℝ), ∑ a, sg a * diagonal sg a m * X a = X m := fun m X => by
    simp only [diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ, ite_true]
    linear_combination X m * sg_sq m
  have e2 : ∀ i (X : Fin 4 → ℝ), ∑ b, sg b * diagonal sg i b * X b = X i := fun i X => by
    simp only [diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true]
    linear_combination X i * sg_sq i
  have hD : ∀ i m j k l, Dg3 (gpull g (qrt C x)) 0 i m j k l = Dg3 g x i m j k l + C m i j k l + C i m j k l :=
    fun i m j k l => by rw [b3, hη, e1 m fun a => C a i j k l, e2 i fun b => C b m j k l]
  obtain ⟨W, hW, h0W, hinj⟩ := injOn_near (φ := qrt C x) (qrt_contDiff C x).contDiffAt (by rw [hj, det_one]; exact one_ne_zero)
  refine ⟨{z | qrt C x z ∈ U ∧ (jac (qrt C x) z).det ≠ 0} ∩ W, qrt C x, 0, hV.inter hW, ⟨h0V, h0W⟩, qrt_zero C x,
    fun z hz => hz.1.1, hinj.mono Set.inter_subset_right, fun a => (qrt_cd C x a).contDiffOn, fun z hz => hz.1.2, hj, n1, b2,
    fun μ ν c => ?_, fun α c d => ?_⟩
  · rw [lgdet_eq, f1, k1, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by rw [hD]; ring
  · have e : ∀ μ, sg μ * (Dg3 (gpull g (qrt C x)) 0 μ α μ c d - Dg3 (gpull g (qrt C x)) 0 μ μ α c d / 2)
        = sg μ * (Dg3 g x μ α μ c d - Dg3 g x μ μ α c d / 2) + sg μ * C α μ μ c d := fun μ => by
      rw [hD, hD, hC.1 μ α μ c d]; ring
    rw [f2, k2]
    simp only [e, sum_add_distrib]
    ring

/-- `CoordThird`: (i) from `scal_chart`; (ii) forward from (i) and the symmetry of derivatives, backward from `qrt_coords`
and `solve_quartic`. -/
theorem coordThird : CoordThird := by
  intro U g hU hC3 hs hd x hx
  have hg : Fld 3 g U := ⟨hU, hC3, hs, hd⟩
  refine ⟨fun V φ y₀ hV hy hφx hm hφ hJ h0 => ?_, fun hη h0 a K => ⟨?_, ?_⟩⟩
  · have h := scal_chart hg hV hm hφ hJ hy h0
    rwa [hφx] at h
  · rintro ⟨V, φ, y₀, hV, hy, hφx, hm, -, hφ, hJ, hj1, k0, -, ka, kK⟩
    have hg' := gpull_fld3 hg hV hm hφ hJ
    have hl : ContDiffAt ℝ 3 (lgdet (gpull g φ)) y₀ := lgs_C2 (n := 3) (C3at hg' hy) (hg'.2.2.2 y₀ hy)
    have hc : ∀ α, ContDiffAt ℝ 2 (conG (gpull g φ) α) y₀ := fun α =>
      conG_Cn (n := 2) (k := 3) (by norm_num) (C3at hg' hy) (hg'.2.2.2 y₀ hy).ne α
    refine ⟨fun μ ν c => ⟨by rw [← ka, ← ka]; exact pd3_comm12 hl μ ν c, by rw [← ka, ← ka]; exact pd3_comm23 hl μ ν c⟩,
      fun α c d => by rw [← kK, ← kK]; exact pd2_comm (hc α) c d, fun c => ?_⟩
    have hφd : DifferentiableAt ℝ φ y₀ :=
      differentiableAt_pi.2 fun a => ((hφ a).contDiffAt (hV.mem_nhds hy)).differentiableAt (by norm_num)
    have hGd : DifferentiableAt ℝ (scal g (ricci g)) (φ y₀) := by rw [hφx]; exact scal_diff hg hx
    have hη' : g x = diagonal sg := hη
    have hgη : gpull g φ y₀ = diagonal sg := by rw [gpull, hj1, hφx, hη']; simp
    have h := (scal_chart hg hV hm hφ hJ hy k0).2 c
    rw [pd_chain hφd hGd, hj1, hφx, hgη, inv_eta] at h
    simp only [ka, kK, diag_l, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h
    exact h.symm
  · rintro ⟨hsa, hsK, htr⟩
    have hl : ContDiffAt ℝ 3 (lgdet g) x := lgs_C2 (n := 3) (C3at hg hx) (hd x hx)
    have hc : ∀ α, ContDiffAt ℝ 2 (conG g α) x := fun α =>
      conG_Cn (n := 2) (k := 3) (by norm_num) (C3at hg hx) (hd x hx).ne α
    have k : ∀ c, pd (scal g (ricci g)) c x = ∑ α, pd2 (conG g α) α c x + ∑ μ, sg μ * pd3 (lgdet g) μ μ c x := fun c => by
      have h := (scal_jet hg hx h0).2.2 c
      have hi : (g x)⁻¹ = diagonal sg := by rw [hη]; exact inv_eta
      rw [hi] at h
      simp only [diag_l] at h
      exact h
    obtain ⟨C, hC, cA, cB⟩ := (solve_quartic sg sg_pm (fun b c d => a b c d - pd3 (lgdet g) b c d x)
      (fun α c d => -(sg α * (K α c d - pd2 (conG g α) c d x)))
      (fun b c d => by rw [(hsa b c d).1, pd3_comm12 hl b c d])
      (fun b c d => by rw [(hsa b c d).2, pd3_comm23 hl b c d])
      (fun α c d => by rw [hsK α c d, pd2_comm (hc α) c d])).2 (fun c => by
        have h1 : ∑ α, K α α c + ∑ μ, sg μ * a μ μ c = pd (scal g (ricci g)) c x := htr c
        have e : ∀ α, sg α * -(sg α * (K α α c - pd2 (conG g α) α c x)) = -(K α α c - pd2 (conG g α) α c x) := fun α => by
          linear_combination -(K α α c - pd2 (conG g α) α c x) * sg_sq α
        rw [sum_congr rfl fun α _ => e α]
        simp only [mul_sub, sum_sub_distrib, sum_neg_distrib]
        linarith [k c])
    obtain ⟨V, φ, y₀, hV, hy, hφx, hm, hinj, hφ, hJ, hj1, q1, q2, q3, q4⟩ := qrt_coords hg hx hη h0 hC
    refine ⟨V, φ, y₀, hV, hy, hφx, hm, hinj, hφ, hJ, hj1, q1, q2, fun μ ν c => ?_, fun α c d => ?_⟩
    · rw [q3, cA]; ring
    · rw [q4, cB]; linear_combination (K α c d - pd2 (conG g α) c d x) * sg_sq α

/-! ## The coordinates of `CoordThirdFlat` -/

/-- Where the first derivatives of h(x(x')) vanish and det ∂x/∂x' ≠ 0, the first derivatives of h vanish. -/
theorem pd_zero_of_comp {h : Pt → ℝ} {φ : Pt → Pt} {y : Pt} (hφ : DifferentiableAt ℝ φ y) (hh : DifferentiableAt ℝ h (φ y))
    (hJ : (jac φ y).det ≠ 0) (h0 : ∀ c, pd (fun w => h (φ w)) c y = 0) (a : Fin 4) : pd h a (φ y) = 0 := by
  have hv : (fun a => pd h a (φ y)) ᵥ* jac φ y = 0 := by
    funext c
    have := h0 c
    rw [pd_chain hφ hh] at this
    show ∑ a, pd h a (φ y) * jac φ y a c = 0
    rw [← this]
    exact sum_congr rfl fun a _ => mul_comm _ _
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hJ hv) a

/-- Fields that agree near a point have there the same derivatives of the g_μν, of the determinant and of Σ_μν g^{μν} Γ^α_μν. -/
theorem third_congr {g₁ g₂ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (e : g₁ =ᶠ[𝓝 y] g₂) :
    (∀ μ ν c, pd (fun z => g₁ z μ ν) c y = pd (fun z => g₂ z μ ν) c y) ∧
    (∀ a, pd (fun z => (g₁ z).det) a y = pd (fun z => (g₂ z).det) a y) ∧
    (∀ a b, pd2 (fun z => (g₁ z).det) a b y = pd2 (fun z => (g₂ z).det) a b y) ∧
    (∀ a b c, pd3 (fun z => (g₁ z).det) a b c y = pd3 (fun z => (g₂ z).det) a b c y) ∧
    (∀ α, conG g₁ α y = conG g₂ α y) ∧ (∀ α c, pd (conG g₁ α) c y = pd (conG g₂ α) c y) ∧
    ∀ α c d, pd2 (conG g₁ α) c d y = pd2 (conG g₂ α) c d y := by
  have ee : ∀ μ ν, (fun z => g₁ z μ ν) =ᶠ[𝓝 y] fun z => g₂ z μ ν := fun μ ν => e.mono fun z hz => by simp only [hz]
  have ed : (fun z => (g₁ z).det) =ᶠ[𝓝 y] fun z => (g₂ z).det := e.mono fun z hz => by simp only [hz]
  have ec : ∀ α, conG g₁ α =ᶠ[𝓝 y] conG g₂ α := fun α => by
    filter_upwards [e.eventually_nhds] with z hz
    have h1 : ∀ μ ν c, pd (fun w => g₁ w μ ν) c z = pd (fun w => g₂ w μ ν) c z := fun μ ν c =>
      pd_eq_of_eventuallyEq (hz.mono fun w hw => by simp only [hw]) c
    simp only [conG, Γ, chr, br, h1, hz.self_of_nhds]
  exact ⟨fun μ ν c => pd_eq_of_eventuallyEq (ee μ ν) c, fun a => pd_eq_of_eventuallyEq ed a, fun a b => pd2_congr ed a b,
    fun a b c => pd3_congr ed a b c, fun α => (ec α).self_of_nhds, fun α c => pd_eq_of_eventuallyEq (ec α) c,
    fun α c d => pd2_congr (ec α) c d⟩

/-- Leg 51f's `exists_normal` with the substitution of class C⁴ (it is of the second degree). -/
theorem exists_normal4 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) (hL : Lor (g x)) :
    ∃ (V : Set Pt) (φ : Pt → Pt), IsOpen V ∧ (0 : Pt) ∈ V ∧ (∀ y ∈ V, φ y ∈ U) ∧ (∀ i, ContDiffOn ℝ 4 (fun z => φ z i) V) ∧
      (∀ y ∈ V, (jac φ y).det ≠ 0) ∧ φ 0 = x ∧ gpull g φ 0 = diagonal sg ∧ ∀ i j c, pd (fun z => gpull g φ z i j) c 0 = 0 := by
  obtain ⟨A, hA, hAg⟩ := hL
  set B := A⁻¹ with hB
  have hAB : A * B = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA)
  have hd : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hg.2.2.2 y hy).ne
  obtain ⟨n1, n2⟩ := nrm_flat hg.1 hg.2.1 hg.2.2.1 hd hx
  have hNc : ContDiff ℝ 4 (nrm g x) := contDiff_pi.2 fun a => nrm_contDiff g x a
  have hBc : ContDiff ℝ 4 fun z : Pt => B.mulVec z := contDiff_pi.2 fun a => mulVec_contDiff B a
  have hφ : ContDiff ℝ 4 fun z => nrm g x (B.mulVec z) := hNc.comp hBc
  have hB0 : B.mulVec (0 : Pt) = 0 := mulVec_zero B
  have hc := fun y => gpull_comp (g := g) (ψ := nrm g x) (φ := fun z => B.mulVec z) (y := y)
    (hNc.differentiable (by norm_num) _) (hBc.differentiable (by norm_num) _)
  have hj0 : jac (fun z => nrm g x (B.mulVec z)) 0 = B := by
    rw [(hc 0).1, hB0, n1, one_mul, Einstein1915.Nov18.jac_mulVec]
  have h0 : nrm g x (B.mulVec 0) = x := by rw [hB0, nrm_zero]
  have hdet : Continuous fun z => (jac (fun z => nrm g x (B.mulVec z)) z).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact ((contDiff_pi.1 hφ i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  refine ⟨(fun z => nrm g x (B.mulVec z)) ⁻¹' U ∩ {z | (jac (fun z => nrm g x (B.mulVec z)) z).det ≠ 0},
    fun z => nrm g x (B.mulVec z), (hg.1.preimage hφ.continuous).inter (isOpen_ne_fun hdet continuous_const),
    ⟨by show nrm g x (B.mulVec 0) ∈ U; rw [h0]; exact hx, ?_⟩, fun y hy => hy.1,
    fun i => (contDiff_pi.1 hφ i).contDiffOn, fun y hy => hy.2, h0, ?_, ?_⟩
  · show (jac (fun z => nrm g x (B.mulVec z)) 0).det ≠ 0
    rw [hj0]; intro h
    have := congrArg det hAB; rw [det_mul, h, mul_zero, det_one] at this; exact zero_ne_one this
  · rw [gpull, hj0, h0, hAg, flat0]
    calc _ = (A * B).transpose * diagonal sg * (A * B) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hAB]; simp
  · intro i j c
    have e : (fun z => gpull g (fun z => nrm g x (B.mulVec z)) z i j)
        = fun z => gpull (gpull g (nrm g x)) (fun z => B.mulVec z) z i j := by
      funext z; rw [(hc z).2]
    rw [e]
    refine gpull_pd_zero (fun a => (mulVec_contDiff B a).contDiffAt) (fun a b => ?_) (fun a b c => ?_)
      (fun μ a b => pd2_mulVec B μ a b 0) i j c
    · rw [hB0]
      refine (Einstein1915.Nov4.gpull_C2 (fun a => (nrm_contDiff g x a).contDiffAt) (fun a b => ?_) a b).differentiableAt
        (by norm_num)
      rw [nrm_zero]; exact (hg.2.1 a b).contDiffAt (hg.1.mem_nhds hx)
    · rw [hB0]; exact n2 a b c

/-- Leg 80f's coordinates for W = 0, of class C⁴: g_μν = diag(−1, −1, −1, 1) with vanishing first derivatives at 0 and second
derivatives H with Σ_a ε_a H_{aa,cd} = 0 and Σ_j ε_j H_{aj,jd} = 0, where G = 0 at the point. -/
theorem coords_flat4 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U)
    (hL : Lor (g x)) (hG : scal g (ricci g) x = 0) :
    ∃ (V : Set Pt) (φ : Pt → Pt), IsOpen V ∧ (0 : Pt) ∈ V ∧ φ 0 = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ 4 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧ gpull g φ 0 = diagonal sg ∧
      (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c 0 = 0) ∧
      (∀ c d, ∑ a, sg a * H2 (gpull g φ) 0 a a c d = 0) ∧ ∀ a d, ∑ j, sg j * H2 (gpull g φ) 0 a j j d = 0 := by
  obtain ⟨V₀, ψ, hV₀, h0V₀, hm, hψ, hJψ, hψ0, hη, hp⟩ := exists_normal4 hg hx hL
  have hψ3 : ∀ i, ContDiffOn ℝ 3 (fun z => ψ z i) V₀ := fun i => (hψ i).of_le (by norm_num)
  have hg₁ : Fld 2 (gpull g ψ) V₀ := gpull_fld hg hV₀ hm hψ3 hJψ
  have hT : ∑ i, ∑ k, sg i * sg k * (H2 (gpull g ψ) 0 i i k k - H2 (gpull g ψ) 0 i k i k) = scal g (ricci g) x := by
    show Tf (H2 (gpull g ψ) 0) = _
    rw [← gsc_at hg₁ h0V₀ hp (s := 1) (by norm_num) (by rw [one_smul]; exact hη), gsc_gpull hg hV₀ hm hψ3 hJψ h0V₀,
      gsc_eq hg (hm 0 h0V₀), hψ0]
  obtain ⟨C, ⟨C1, C2⟩, cv, cw⟩ := cubic_exists sg sg_pm (H2 (gpull g ψ) 0) (H2_sy hg₁ h0V₀).2 (fun _ _ => 0)
    (by rw [hT, hG]; simp)
  have hj := jac_cub_zero C1 C2
  have c0 : cub C 0 = 0 := by funext a; simp [cub]
  have hcubc : Continuous (cub C) := continuous_pi fun a => (cub_cd (n := 1) C a).continuous
  have hdetc : Continuous fun z => (jac (cub C) z).det :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      ((cub_cd (n := 1) C i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  set V : Set Pt := {z | cub C z ∈ V₀ ∧ (jac (cub C) z).det ≠ 0} with hVdef
  have hV : IsOpen V := (hV₀.preimage hcubc).inter (isOpen_ne_fun hdetc continuous_const)
  have h0V : (0 : Pt) ∈ V := ⟨by rw [c0]; exact h0V₀, by rw [hj, det_one]; exact one_ne_zero⟩
  have hψd : ∀ z ∈ V₀, DifferentiableAt ℝ ψ z := fun z hz =>
    differentiableAt_pi.2 fun a => ((hψ a).contDiffAt (hV₀.mem_nhds hz)).differentiableAt (by norm_num)
  have hcd : ∀ z, DifferentiableAt ℝ (cub C) z := fun z =>
    differentiableAt_pi.2 fun a => (cub_cd (n := 1) C a).differentiable one_ne_zero z
  have hcomp := fun z (hz : z ∈ V) => gpull_comp (g := g) (hψd _ hz.1) (hcd z)
  have hφ : ∀ a, ContDiffOn ℝ 4 (fun z => ψ (cub C z) a) V := fun a =>
    (hψ a).comp (contDiff_pi.2 fun b => cub_cd C b).contDiffOn fun z hz => hz.1
  have hJ : ∀ z ∈ V, (jac (fun z => ψ (cub C z)) z).det ≠ 0 := fun z hz => by
    rw [(hcomp z hz).1, det_mul]; exact mul_ne_zero (hJψ _ hz.1) hz.2
  have ev : ∀ i m, (fun z => gpull g (fun z => ψ (cub C z)) z i m) =ᶠ[𝓝 0] fun z => gpull (gpull g ψ) (cub C) z i m :=
    fun i m => by filter_upwards [hV.mem_nhds h0V] with z hz using by rw [(hcomp z hz).2]
  obtain ⟨b0, b1, b2⟩ := gpull_cub_jet C1 C2 hg₁ h0V₀ hη hp
  have n0 : gpull g (fun z => ψ (cub C z)) 0 = diagonal sg := by rw [← (hcomp 0 h0V).2]; exact b0
  have n1 : ∀ i m c, pd (fun z => gpull g (fun z => ψ (cub C z)) z i m) c 0 = 0 := fun i m c => by
    rw [pd_eq_of_eventuallyEq (ev i m) c]; exact b1 i m c
  have n2 : ∀ i j k l, H2 (gpull g fun z => ψ (cub C z)) 0 i j k l
      = H2 (gpull g ψ) 0 i j k l + C i j k l + C j i k l := fun i j k l => by
    rw [← b2]; exact pd2_congr (ev i j) k l
  obtain ⟨W, hW, h0W, hinj⟩ := injOn_near (φ := fun z => ψ (cub C z))
    ((contDiffAt_pi.2 fun a => ((hφ a).contDiffAt (hV.mem_nhds h0V)).of_le (by norm_num))) (hJ 0 h0V)
  exact ⟨V ∩ W, fun z => ψ (cub C z), hV.inter hW, ⟨h0V, h0W⟩, by show ψ (cub C 0) = x; rw [c0, hψ0],
    fun z hz => hm _ hz.1.1, hinj.mono Set.inter_subset_right, fun a => (hφ a).mono Set.inter_subset_left,
    fun z hz => hJ z hz.1, n0, n1, fun c d => by simp only [n2]; exact cv c d,
    fun a d => by simp only [n2]; exact (cw a d).trans (by simp)⟩

/-- For g_μν = diag(−1, −1, −1, 1), ∂g_μν = 0, Σ_a ε_a H_{aa,cd} = 0, Σ_j ε_j H_{aj,jd} = 0 (H the second derivatives) and
∂³ lg √−g = 0 at a point: det g is constant to the third order there and Σ_μν g^{μν} Γ^α_μν vanishes to the first. -/
theorem flat_det_third {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 3 g U) {y : Pt} (hy : y ∈ U)
    (hη : g y = diagonal sg) (h0 : ∀ a b c, pd (fun w => g w a b) c y = 0) (v : ∀ c d, ∑ a, sg a * H2 g y a a c d = 0)
    (w : ∀ a d, ∑ j, sg j * H2 g y a j j d = 0) (h3 : ∀ a b c, pd3 (lgdet g) a b c y = 0) :
    (∀ a, pd (fun z => (g z).det) a y = 0) ∧ (∀ a b, pd2 (fun z => (g z).det) a b y = 0) ∧
    (∀ a b c, pd3 (fun z => (g z).det) a b c y = 0) ∧ (∀ α, conG g α y = 0) ∧ ∀ α c, pd (conG g α) c y = 0 := by
  obtain ⟨f1, f2, f3, -, f5⟩ := flat_coords hg.1 (fld_two hg).2.1 hg.2.2.1 hg.2.2.2 hy hη h0 (fun _ _ => 0) v
    (fun a d => by rw [w a d]; simp)
  have l12 := lgs_jet_of_det (fun a b => (C3at hg hy a b).of_le (by norm_num)) (hg.2.2.2 y hy) f1 f2
  exact ⟨f1, f2, det_third_of_lgs (C3at hg hy) (hg.2.2.2 y hy) l12.1 l12.2 h3, fun α => by simp [conG, f3], f5⟩

/-- `CoordThirdFlat`: forward from (i), as det ∂x/∂x' ≠ 0; backward by `coords_flat4`, then (ii) of `coordThird` with a = 0 and
K = 0, and `flat_det_third` in the coordinates so obtained. -/
theorem coordThirdFlat : CoordThirdFlat := by
  intro U g hU hC3 hs hd x hx hL
  have hg : Fld 3 g U := ⟨hU, hC3, hs, hd⟩
  constructor
  · rintro ⟨V, φ, y₀, hV, hy, hφx, hm, -, hφ, hJ, -, k0, d1, d2, d3, -, c1, c2⟩
    have hg' := gpull_fld3 hg hV hm hφ hJ
    have l12 := lgs_jet_of_det (fun a b => (C3at hg' hy a b).of_le (by norm_num)) (hg'.2.2.2 y₀ hy) d1 d2
    have l3 := lgs_third_of_det (C3at hg' hy) (hg'.2.2.2 y₀ hy) d1 d2 d3
    obtain ⟨s1, s2⟩ := scal_chart hg hV hm hφ hJ hy k0
    have hφd : DifferentiableAt ℝ φ y₀ :=
      differentiableAt_pi.2 fun a => ((hφ a).contDiffAt (hV.mem_nhds hy)).differentiableAt (by norm_num)
    have z : ∀ c, pd (fun y => scal g (ricci g) (φ y)) c y₀ = 0 := fun c => by
      rw [s2 c]; simp only [lgdet_eq, l3, c2, mul_zero, sum_const_zero, add_zero]
    have z' := pd_zero_of_comp hφd (scal_diff hg (hm hy)) (hJ y₀ hy) z
    rw [hφx] at s1 z'
    exact ⟨by rw [s1]; simp only [lgdet_eq, l12.2, c1, mul_zero, sum_const_zero, add_zero], z'⟩
  · rintro ⟨hG0, hG1⟩
    obtain ⟨V₂, φ₂, hV₂, h0V₂, hφ₂x, hm₂, hinj₂, hφ₂, hJ₂, n0, n1, v, w⟩ := coords_flat4 (fld_two hg) hx hL hG0
    have hg₂ : Fld 3 (gpull g φ₂) V₂ := gpull_fld3 hg hV₂ hm₂ hφ₂ hJ₂
    have hd₂ : ∀ z ∈ V₂, DifferentiableAt ℝ φ₂ z := fun z hz =>
      differentiableAt_pi.2 fun a => ((hφ₂ a).contDiffAt (hV₂.mem_nhds hz)).differentiableAt (by norm_num)
    have hG₂ : ∀ c, pd (scal (gpull g φ₂) (ricci (gpull g φ₂))) c 0 = 0 := fun c => by
      have ev : scal (gpull g φ₂) (ricci (gpull g φ₂)) =ᶠ[𝓝 0] fun y => scal g (ricci g) (φ₂ y) := by
        filter_upwards [hV₂.mem_nhds h0V₂] with z hz using scal_gpull3 hg hV₂ hm₂ hφ₂ hJ₂ hz
      rw [pd_eq_of_eventuallyEq ev c, pd_chain (hd₂ 0 h0V₂) (by rw [hφ₂x]; exact scal_diff hg hx), hφ₂x]
      simp only [hG1, mul_zero, sum_const_zero]
    obtain ⟨V₃, φ₃, y₃, hV₃, hy₃, hφ₃x, hm₃, hinj₃, hφ₃, hJ₃, hj1, k0, k2, ka, kK⟩ :=
      ((coordThird V₂ (gpull g φ₂) hg₂.1 hg₂.2.1 hg₂.2.2.1 hg₂.2.2.2 0 h0V₂).2 n0 n1 (fun _ _ _ => 0) (fun _ _ _ => 0)).2
        ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun c => by rw [hG₂ c]; simp⟩
    have hg₃ := gpull_fld3 hg₂ hV₃ hm₃ hφ₃ hJ₃
    have m0 : gpull (gpull g φ₂) φ₃ y₃ = diagonal sg := by rw [gpull, hj1, hφ₃x, n0]; simp
    have hH : H2 (gpull (gpull g φ₂) φ₃) y₃ = H2 (gpull g φ₂) 0 := by funext i j k l; exact k2 i j k l
    obtain ⟨f1, f2, f4, f3, f5⟩ := flat_det_third hg₃ hy₃ m0 k0 (fun c d => by rw [hH]; exact v c d)
      (fun a d => by rw [hH]; exact w a d) ka
    have hd₃ : ∀ z ∈ V₃, DifferentiableAt ℝ φ₃ z := fun z hz =>
      differentiableAt_pi.2 fun a => ((hφ₃ a).contDiffAt (hV₃.mem_nhds hz)).differentiableAt (by norm_num)
    have hcomp := fun z (hz : z ∈ V₃) => gpull_comp (g := g) (ψ := φ₂) (φ := φ₃) (hd₂ _ (hm₃ hz)) (hd₃ z hz)
    have ev : gpull g (fun z => φ₂ (φ₃ z)) =ᶠ[𝓝 y₃] gpull (gpull g φ₂) φ₃ := by
      filter_upwards [hV₃.mem_nhds hy₃] with z hz using (hcomp z hz).2.symm
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := third_congr ev
    exact ⟨V₃, fun z => φ₂ (φ₃ z), y₃, hV₃, hy₃, by show φ₂ (φ₃ y₃) = x; rw [hφ₃x, hφ₂x], fun z hz => hm₂ (hm₃ hz),
      hinj₂.comp hinj₃ hm₃,
      fun a => (hφ₂ a).comp (contDiffOn_pi.2 hφ₃) hm₃,
      fun z hz => by rw [(hcomp z hz).1, det_mul]; exact mul_ne_zero (hJ₂ _ (hm₃ hz)) (hJ₃ z hz),
      by rw [ev.self_of_nhds]; exact m0, fun μ ν c => (t1 μ ν c).trans (k0 μ ν c), fun a => (t2 a).trans (f1 a),
      fun a b => (t3 a b).trans (f2 a b), fun a b c => (t4 a b c).trans (f4 a b c),
      fun α => (t5 α).trans (f3 α), fun α c => (t6 α c).trans (f5 α c), fun α c d => (t7 α c d).trans (kK α c d)⟩

/-! ## The forms of the fourth degree -/

/-- The forms of the fourth degree of the substitution, q_a = (e_a/24) Σ C_{a,bcdf} z_b z_c z_d z_f. -/
noncomputable def qf (e : Fin 4 → ℝ) (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a : Fin 4) (z : Pt) : ℝ :=
  e a / 24 * ∑ b, ∑ c, ∑ d, ∑ f, C a b c d f * (z b * z c * z d * z f)

/-- The forms of the fourth degree in the forms of the third: q_a = (e_a/4) Σ_j z_j (⅙ Σ C_{a,jklm} z_k z_l z_m). -/
theorem qf_eq (e : Fin 4 → ℝ) (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a : Fin 4) (z : Pt) :
    qf e C a z = e a / 4 * ∑ j, z j * Cq C a j z := by
  simp only [qf, Cq, Pq, zero_add, mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun f _ => by ring

/-- The substitution of the fourth degree is x_a = p_a + x'_a + q_a(x') with the forms `qf` for e = ε. -/
theorem qrt_eq (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (p z : Pt) (a : Fin 4) :
    qrt C p z a = p a + z a + qf sg C a z := by
  rw [qf_eq, qrt]

section Forms

variable {C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hC : Sy4 C)
include hC

/-- ∂q_a/∂z_c = e_a (⅙ Σ C_{a,cjkl} z_j z_k z_l). -/
theorem pd_qf (e : Fin 4 → ℝ) (a c : Fin 4) (z : Pt) : pd (qf e C a) c z = e a * Cq C a c z := by
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun x : Pt => x i) z := fun i => by fun_prop
  rw [show qf e C a = fun z => e a / 4 * ∑ j, z j * Cq C a j z from funext (qf_eq e C a),
    pd_const_mul (DifferentiableAt.fun_sum fun j _ => (hd j).fun_mul (Cq_d C a j z)), pd_zCq hC]
  ring

/-- ∂²q_a/∂z_c∂z_d = e_a (½ Σ C_{a,cdkl} z_k z_l). -/
theorem pd2_qf (e : Fin 4 → ℝ) (a c d : Fin 4) (z : Pt) : pd2 (qf e C a) c d z = e a * Pq (C a) c d z := by
  rw [pd2, show pd (qf e C a) c = fun z => e a * Cq C a c z from funext (pd_qf hC e a c), pd_const_mul (Cq_d C a c z), pd_Cq hC]

end Forms

/-- The forms q_a of the substitution x_a = p_a + z_a + q_a(z) as functions: for e_i = ±1, A symmetric, B symmetric in its last
two indices and Σ_i e_i A_{iic} = Σ_a e_a B_{a,ac}, q_a = (e_a/24) Σ C_{a,bcdf} z_b z_c z_d z_f (`qf`), C symmetric in b, c, d,
f, with Σ_a ∂q_a/∂z_a = ⅙ Σ A_{bcd} z_b z_c z_d and Σ_i e_i ∂²q_a/∂z_i² = ½ e_a Σ B_{a,cd} z_c z_d for every z. -/
theorem quartic_forms (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (A B : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hA1 : ∀ b c d, A b c d = A c b d) (hA2 : ∀ b c d, A b c d = A b d c) (hB : ∀ a c d, B a c d = B a d c)
    (h : ∀ c, ∑ i, e i * A i i c = ∑ a, e a * B a a c) :
    ∃ C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, Sy4 C ∧ ∀ z : Pt,
      ∑ a, pd (qf e C a) a z = 1 / 6 * ∑ b, ∑ c, ∑ d, A b c d * (z b * z c * z d) ∧
      ∀ a, ∑ i, e i * pd2 (qf e C a) i i z = e a / 2 * ∑ c, ∑ d, B a c d * (z c * z d) := by
  obtain ⟨C, hC, cA, cB⟩ := (solve_quartic e he A B hA1 hA2 hB).2 h
  refine ⟨C, hC, fun z => ⟨?_, fun a => ?_⟩⟩
  · have sw : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, ∑ a, ∑ j, ∑ k, ∑ l, f a j k l = ∑ j, ∑ k, ∑ l, ∑ a, f a j k l :=
      fun f => by
        rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun k _ => sum_comm
    simp only [pd_qf hC, Cq, Pq, zero_add, ← cA, mul_sum, sum_mul]
    rw [sw]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun a _ => by ring
  · have sw : ∀ f : Fin 4 → Fin 4 → Fin 4 → ℝ, ∑ i, ∑ k, ∑ l, f i k l = ∑ k, ∑ l, ∑ i, f i k l := fun f => by
      rw [sum_comm]; exact sum_congr rfl fun k _ => sum_comm
    simp only [pd2_qf hC, Pq, zero_add, ← cB, mul_sum, sum_mul]
    rw [sw]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring

/-! ## An example -/

/-- g_μν = diag(−(1 + t³), −(1 + t³), −(1 + t³), 1) with t = x_4: ds² = −(1 + t³)(dx_1² + dx_2² + dx_3²) + dt². -/
noncomputable def flrwCube (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![-(1 + y 3 ^ 3), -(1 + y 3 ^ 3), -(1 + y 3 ^ 3), 1]

/-- The g_μν of the example. -/
theorem flrwCube_apply (y : Pt) (i j : Fin 4) :
    flrwCube y i j = if i = j then (if i = 3 then 1 else -(1 + y 3 ^ 3)) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [flrwCube]

/-- The derivatives of a function of x_4 alone. -/
theorem pd_line {F : ℝ → ℝ} {F' : ℝ} {z : Pt} (hF : HasDerivAt F F' (z 3)) (c : Fin 4) :
    pd (fun w : Pt => F (w 3)) c z = if c = 3 then F' else 0 := by
  have h : HasFDerivAt (fun w : Pt => F (w 3)) (F' • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)) z :=
    hF.comp_hasFDerivAt z (hasFDerivAt_apply 3 z)
  rw [pd, h.fderiv]
  by_cases hc : c = 3
  · subst hc; simp
  · simp [hc, Ne.symm hc]

/-- −(1 + t³) at t = 0: the first and second derivatives vanish and the third derivative with respect to t is −6. -/
theorem cube_jet : (∀ c, pd (fun w : Pt => -(1 + w 3 ^ 3)) c 0 = 0) ∧ (∀ c d, pd2 (fun w : Pt => -(1 + w 3 ^ 3)) c d 0 = 0) ∧
    ∀ c d e, pd3 (fun w : Pt => -(1 + w 3 ^ 3)) c d e 0 = if c = 3 ∧ d = 3 ∧ e = 3 then -6 else 0 := by
  have z0 : ∀ c, pd (fun _ : Pt => (0 : ℝ)) c = fun _ => 0 := fun c => funext fun z => pd_const 0 c
  have p1 : ∀ c, pd (fun w : Pt => -(1 + w 3 ^ 3)) c = fun z => if c = 3 then -(3 * z 3 ^ 2) else 0 := fun c =>
    funext fun z => pd_line (F := fun t => -(1 + t ^ 3)) (by
      convert ((hasDerivAt_pow 3 (z 3)).const_add 1).neg using 1) c
  have q1 : ∀ c, pd (fun w : Pt => -(3 * w 3 ^ 2)) c = fun z => if c = 3 then -(6 * z 3) else 0 := fun c =>
    funext fun z => pd_line (F := fun t => -(3 * t ^ 2)) (by
      convert ((hasDerivAt_pow 2 (z 3)).const_mul 3).neg using 1
      norm_num; ring) c
  have q2 : ∀ c, pd (fun w : Pt => -(6 * w 3)) c = fun z => if c = 3 then -6 else 0 := fun c =>
    funext fun z => pd_line (F := fun t => -(6 * t)) (by
      convert ((hasDerivAt_id (z 3)).const_mul 6).neg using 1 <;> first | rfl | norm_num) c
  have p2 : ∀ c d, pd (pd (fun w : Pt => -(1 + w 3 ^ 3)) c) d = fun z => if c = 3 ∧ d = 3 then -(6 * z 3) else 0 := fun c d => by
    rw [p1]
    by_cases hc : c = 3
    · rw [show (fun z : Pt => if c = 3 then -(3 * z 3 ^ 2) else 0) = fun z => -(3 * z 3 ^ 2) from
        funext fun z => by simp [hc], q1]
      funext z; simp [hc]
    · rw [show (fun z : Pt => if c = 3 then -(3 * z 3 ^ 2) else 0) = fun _ => 0 from funext fun z => by simp [hc], z0]
      funext z; simp [hc]
  refine ⟨fun c => by rw [p1]; simp, fun c d => by rw [pd2, p2]; simp, fun c d e => ?_⟩
  show pd (pd (pd (fun w : Pt => -(1 + w 3 ^ 3)) c) d) e 0 = _
  rw [p2]
  by_cases hc : c = 3
  · by_cases hd : d = 3
    · rw [show (fun z : Pt => if c = 3 ∧ d = 3 then -(6 * z 3) else 0) = fun z => -(6 * z 3) from
        funext fun z => by simp [hc, hd], q2]
      simp [hc, hd]
    · rw [show (fun z : Pt => if c = 3 ∧ d = 3 then -(6 * z 3) else 0) = fun _ => 0 from funext fun z => by simp [hd], z0]
      simp [hd]
  · rw [show (fun z : Pt => if c = 3 ∧ d = 3 then -(6 * z 3) else 0) = fun _ => 0 from funext fun z => by simp [hc], z0]
    simp [hc]

/-- Each g_μν of the example is −(1 + t³), for μ = ν ≠ 4, or a constant. -/
theorem flrwCube_entry (i j : Fin 4) : (i = j ∧ i ≠ 3 ∧ (fun y => flrwCube y i j) = fun w : Pt => -(1 + w 3 ^ 3)) ∨
    (¬ (i = j ∧ i ≠ 3) ∧ ∃ r : ℝ, (fun y => flrwCube y i j) = fun _ => r) := by
  by_cases hij : i = j
  · by_cases h3 : i = 3
    · exact Or.inr ⟨fun h => h.2 h3, 1, funext fun y => by rw [flrwCube_apply]; simp [hij.symm, h3]⟩
    · exact Or.inl ⟨hij, h3, funext fun y => by rw [flrwCube_apply]; simp [hij.symm, h3]⟩
  · exact Or.inr ⟨fun h => hij h.1, 0, funext fun y => by rw [flrwCube_apply]; simp [hij]⟩

/-- The derivatives of the g_μν of the example at 0, to the third order. -/
theorem flrwCube_jet (i j : Fin 4) : (∀ c, pd (fun y => flrwCube y i j) c 0 = 0) ∧
    (∀ c d, pd2 (fun y => flrwCube y i j) c d 0 = 0) ∧
    ∀ c d e, Dg3 flrwCube 0 i j c d e = if i = j ∧ i ≠ 3 ∧ c = 3 ∧ d = 3 ∧ e = 3 then -6 else 0 := by
  have z0 : ∀ (r : ℝ) c, pd (fun _ : Pt => r) c = fun _ => 0 := fun r c => funext fun z => pd_const r c
  rcases flrwCube_entry i j with ⟨hij, h3, e⟩ | ⟨h, r, e⟩
  · refine ⟨fun c => by rw [e]; exact cube_jet.1 c, fun c d => by rw [e]; exact cube_jet.2.1 c d, fun c d f => ?_⟩
    show pd3 (fun y => flrwCube y i j) c d f 0 = _
    rw [e, cube_jet.2.2]; subst hij; simp [h3]
  · refine ⟨fun c => by rw [e]; exact pd_const r c, fun c d => by rw [e, pd2, z0]; exact pd_const 0 d, fun c d f => ?_⟩
    show pd (pd (pd (fun y => flrwCube y i j) c) d) f 0 = _
    rw [e, z0, z0, pd_const]
    by_cases h' : i = j ∧ i ≠ 3 ∧ c = 3 ∧ d = 3 ∧ f = 3
    · exact absurd ⟨h'.1, h'.2.1⟩ h
    · simp [h']

/-- The example is a field of class C³ on t > −1. -/
theorem flrwCube_fld : Fld 3 flrwCube {y : Pt | -1 < y 3} := by
  refine ⟨isOpen_lt continuous_const (continuous_apply 3), fun μ ν => ?_, fun y _ μ ν => ?_, fun y hy => ?_⟩
  · rcases flrwCube_entry μ ν with ⟨-, -, e⟩ | ⟨-, r, e⟩
    · rw [e]; exact ContDiff.contDiffOn (by fun_prop)
    · rw [e]; exact contDiffOn_const
  · rw [flrwCube_apply, flrwCube_apply]
    by_cases h : μ = ν
    · rw [h]
    · simp [h, Ne.symm h]
  · have hy' : -1 < y 3 := hy
    have h2 : 0 < y 3 ^ 2 - y 3 + 1 := by nlinarith [sq_nonneg (y 3 - 1 / 2)]
    have hp : 0 < 1 + y 3 ^ 3 := by
      rw [show 1 + y 3 ^ 3 = (y 3 + 1) * (y 3 ^ 2 - y 3 + 1) by ring]; exact mul_pos (by linarith) h2
    rw [flrwCube, det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show -(1 + y 3 ^ 3) * -(1 + y 3 ^ 3) * -(1 + y 3 ^ 3) * 1 = -(1 + y 3 ^ 3) ^ 3 by ring]
    exact neg_neg_of_pos (pow_pos hp 3)

/-- ds² = −(1 + t³)(dx_1² + dx_2² + dx_3²) + dt² at the origin: g_μν = diag(−1, −1, −1, 1), ∂g_μν = 0, G = 0, ∂G/∂t = 18; leg 80f's
coordinates with W = 0 exist; in no C⁴ coordinates with ∂g'_μν = 0 do all ∂³ lg √−g' and all ∂²(Σ g'^{μν} Γ'^α_μν) vanish. -/
theorem coordThird_flrw :
    Fld 3 flrwCube {y : Pt | -1 < y 3} ∧ (0 : Pt) ∈ {y : Pt | -1 < y 3} ∧ flrwCube 0 = Matrix.diagonal ![-1, -1, -1, 1] ∧
    (∀ μ ν c, pd (fun y => flrwCube y μ ν) c 0 = 0) ∧
    scal flrwCube (ricci flrwCube) 0 = 0 ∧ pd (scal flrwCube (ricci flrwCube)) 3 0 = 18 ∧
    (∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = 0 ∧ Set.MapsTo φ V {y : Pt | -1 < y 3} ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
      gpull flrwCube φ y₀ = Matrix.diagonal ![-1, -1, -1, 1] ∧
      (∀ μ ν c, pd (fun y => gpull flrwCube φ y μ ν) c y₀ = 0) ∧
      (∀ a, pd (fun y => (gpull flrwCube φ y).det) a y₀ = 0) ∧
      (∀ a b, pd2 (fun y => (gpull flrwCube φ y).det) a b y₀ = 0) ∧
      (∀ μ ν σ, Γ (gpull flrwCube φ) μ ν σ y₀ = 0) ∧
      (∀ α c, ∑ β, pd2 (fun y => (gpull flrwCube φ y)⁻¹ α β) β c y₀ = 0) ∧
      (∀ α c, pd (fun y => ∑ μ, ∑ ν, (gpull flrwCube φ y)⁻¹ μ ν * Γ (gpull flrwCube φ) μ ν α y) c y₀ = 0)) ∧
    ∀ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V → y₀ ∈ V → φ y₀ = 0 → Set.MapsTo φ V {y : Pt | -1 < y 3} →
      (∀ a, ContDiffOn ℝ 4 (fun z => φ z a) V) → (∀ y ∈ V, (jac φ y).det ≠ 0) →
      (∀ μ ν c, pd (fun y => gpull flrwCube φ y μ ν) c y₀ = 0) →
      ¬ ((∀ μ ν c, pd3 (lgdet (gpull flrwCube φ)) μ ν c y₀ = 0) ∧ ∀ α c d, pd2 (conG (gpull flrwCube φ) α) c d y₀ = 0) := by
  have hg := flrwCube_fld
  have h0U : (0 : Pt) ∈ {y : Pt | -1 < y 3} := by show (-1 : ℝ) < (0 : Pt) 3; simp
  have hη : flrwCube 0 = diagonal sg := by simp [flrwCube, sg]
  have h0 : ∀ μ ν c, pd (fun y => flrwCube y μ ν) c 0 = 0 := fun μ ν c => (flrwCube_jet μ ν).1 c
  have hG0 : scal flrwCube (ricci flrwCube) 0 = 0 := by
    have hH : H2 flrwCube 0 = fun _ _ _ _ => 0 := by funext i j k l; exact (flrwCube_jet i j).2.1 k l
    have h := gsc_at (fld_two hg) h0U h0 (s := 1) (by norm_num) (by rw [one_smul]; exact hη)
    rw [gsc_eq (fld_two hg) h0U, hH] at h
    rw [h]; simp [Tf]
  have hG1 : pd (scal flrwCube (ricci flrwCube)) 3 0 = 18 := by
    obtain ⟨-, -, j3⟩ := scal_jet hg h0U h0
    obtain ⟨t1, t2⟩ := flat_third hg h0U hη h0
    rw [j3 3, hη, inv_eta]
    simp only [diag_l, t1, t2, (flrwCube_jet _ _).2.2]
    simp [Fin.sum_univ_four, sg]
    norm_num
  refine ⟨hg, h0U, hη, h0, hG0, hG1, ?_, fun V φ y₀ hV hy hφx hm hφ hJ k0 ⟨h3, hK⟩ => ?_⟩
  · exact (coordScalar _ flrwCube hg.1 (fld_two hg).2.1 hg.2.2.1 hg.2.2.2 0 h0U).2
      ⟨1, by simp, by rw [hη, transpose_one, Matrix.one_mul, Matrix.mul_one]; rfl⟩ (fun _ _ => 0) (by rw [hG0]; simp)
  · have s2 := (scal_chart hg hV hm hφ hJ hy k0).2
    have hφd : DifferentiableAt ℝ φ y₀ :=
      differentiableAt_pi.2 fun a => ((hφ a).contDiffAt (hV.mem_nhds hy)).differentiableAt (by norm_num)
    have z : ∀ c, pd (fun y => scal flrwCube (ricci flrwCube) (φ y)) c y₀ = 0 := fun c => by
      rw [s2 c]; simp only [h3, hK, mul_zero, sum_const_zero, add_zero]
    have z' := pd_zero_of_comp hφd (scal_diff hg (hm hy)) (hJ y₀ hy) z 3
    rw [hφx, hG1] at z'
    norm_num at z'

end Einstein1915.Nov25
