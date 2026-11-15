import EinsteinFormal.Nov1915.Proofs5
import EinsteinFormal.Nov1915.Statements6

/-!
# Proofs of the statements for the 11 November 1915 addendum

Proves `EinsteinFormal.Nov1915.Statements6` on the calculus layer of the earlier legs:
* the dust scalar (p. 799) and the determinant of the transformed g_μν (p. 801) are algebra;
* S_im = 0 where √−g = 1 (`S13b_zero`) is the step inside leg 4's `L16a_eq`, under C² here;
* the (21a) statements use (21) of 4 November (`eq21`), whose last term vanishes where √−g is constant;
* `EqScalarLaw` uses the identities of (9) and (10) of 25 November (`Nov25.eq9`, `Nov25.eq10`, leg 5) and, for (7),
  `Nov25.eq8`; no lemma of the Bianchi identity (leg 4) is used.
-/

namespace Einstein1915.Nov11

open Einstein1915.Nov4 Einstein1915.Nov25 Filter Topology Finset

/-- Where √−g is constant on an open set, ∂ lg√−g/∂x_τ = 0. -/
theorem pd_lgs_const {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {c : ℝ} (hU : IsOpen U)
    (hc : ∀ y ∈ U, (g y).det = c) {y : Pt} (hy : y ∈ U) (τ : Fin 4) :
    pd (fun z => Real.log (Real.sqrt (-(g z).det))) τ y = 0 := by
  rw [pd_eq_of_eventuallyEq (h := fun _ => Real.log (Real.sqrt (-c)))
    (by filter_upwards [hU.mem_nhds hy] with z hz; rw [hc z hz]) τ, pd_const]

/-- Where √−g is constant on an open set, the left side of (21a) vanishes, as printed and in the 4 November form. -/
theorem lhs21a_const {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {c : ℝ} (hU : IsOpen U)
    (hc : ∀ y ∈ U, (g y).det = c) {x : Pt} (hx : x ∈ U) : lhs21a g x = 0 ∧ lhs21aP g x = 0 := by
  constructor
  · simp only [lhs21a]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rw [pd_eq_of_eventuallyEq (h := fun _ => (0 : ℝ)) (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [pd_lgs_const hU hc hy β, mul_zero]) α, pd_const]
  · simp only [lhs21aP]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rw [pd_eq_of_eventuallyEq (h := fun _ => (0 : ℝ)) (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [pd_lgs_const hU hc hy α, mul_zero]) α, pd_const]

/-- Where √−g = 1 on U, S_im of (13b) vanishes (g C²). -/
theorem S13b_zero {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (h1 : ∀ y ∈ U, (g y).det = -1) {y : Pt} (hy : y ∈ U) (i m : Fin 4) : S13b g i m y = 0 := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => by rw [h1 z hz]; norm_num
  have hneg : ∀ z ∈ U, (g z).det < 0 := fun z hz => by rw [h1 z hz]; norm_num
  have hC1 := C1_of_C2 hU hC2
  have htr : ∀ z ∈ U, ∀ ρ, ∑ l, chr g ρ l l z = 0 := by
    intro z hz ρ
    have h6 := eq6 U g hU hC1 hs hneg z hz ρ
    rw [Finset.sum_congr rfl fun l _ => chr_symm hU hs hz ρ l l, h6.1, h6.2.1, h6.2.2, pd_lgs_zero hU h1 hz ρ]
  have hcd : ∀ l, DifferentiableAt ℝ (chr g i l l) y := fun l => by
    have e : chr g i l l = fun z => -Γ g i l l z := funext fun z => by simp [Γ]
    rw [e]
    exact (Γ_d hU hC2 hdet hy i l l).fun_neg
  have e1 : ∑ l, pd (chr g i l l) m y = 0 := by
    rw [← pd_sum hcd]
    have hev : (fun z => ∑ l, chr g i l l z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hy] with z hz using htr z hz i
    rw [pd_eq_of_eventuallyEq hev, pd_const]
  have e2 : ∑ l, ∑ ρ, chr g i m ρ y * chr g ρ l l y = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun ρ _ => by rw [← Finset.mul_sum, htr y hy ρ, mul_zero]
  simp only [S13b, e1, e2, sub_zero]

/-! ## The statements -/

theorem eqDust : EqDust := by
  intro g ρ u x hu
  refine ⟨?_, ?_, fun hneg hρ => ?_⟩
  · simp only [mixed, Tdust]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  · have e : ∀ μ ν, g x μ ν * Tdust g ρ u μ ν x
        = (Real.sqrt (-(g x).det) * ρ x) * (g x μ ν * u x μ * u x ν) :=
      fun μ ν => by simp only [Tdust]; ring
    simp only [e, ← Finset.mul_sum, hu]
    ring
  · exact mul_ne_zero hρ (Real.sqrt_pos.mpr (by linarith)).ne'

theorem eq16b_16 : Eq16b_16 := by
  intro U g hU hC2 hs h1 x hx
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => by rw [h1 y hy]; norm_num
  have hS := fun i m => S13b_zero hU hC2 hs h1 hx i m
  have hR : ∀ i m, ricci g i m x = R13a g i m x := fun i m => by
    rw [(eq12_13 U g hU hC2 hs hdet x hx i m).1, (eq12_13 U g hU hC2 hs hdet x hx i m).2, hS i m, add_zero]
  refine ⟨hS, hR, fun κ T => ?_⟩
  simp only [hR]

theorem eqDet1 : EqDet1 := by
  intro g φ y
  have hd : (gpull g φ y).det = (jac φ y).det ^ 2 * (g (φ y)).det := by
    simp only [gpull, Matrix.det_mul, Matrix.det_transpose]
    ring
  refine ⟨hd, fun h1 => ?_⟩
  rw [hd, h1]
  constructor
  · intro h
    have h2 : (jac φ y).det * (jac φ y).det = 1 := by linear_combination -h
    exact mul_self_eq_one_iff.mp h2
  · rintro (h | h) <;> rw [h] <;> norm_num

theorem eq21a_const : Eq21a_const := by
  intro U g c hU _ hc κ T hκ x hx
  obtain ⟨h0, h0P⟩ := lhs21a_const hU hc hx
  have hk : ∀ A : ℝ, 0 = -κ * A → A = 0 := fun A h =>
    (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr hκ)
  exact ⟨h0, h0P, fun h => hk _ (h0 ▸ h), fun h => hk _ (h0P ▸ h)⟩

theorem eqScalar : EqScalar := by
  intro U g hU hC2 hs h1 κ T hκ x hx hfe
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => by rw [h1 y hy]; norm_num
  have hneg : ∀ y ∈ U, (g y).det < 0 := fun y hy => by rw [h1 y hy]; norm_num
  have hR := (eq16b_16 U g hU hC2 hs h1 x hx).2.1
  have hL : ∀ a b, L16a g a b x = -κ * T a b x := fun a b => by
    rw [← hfe a b, hR a b]
    exact (eq16a U g hU hC2 hs hdet x hx a b).symm
  have h21 := (eq21 U g hU hC2 hs hneg x hx).2 κ T hL
  have h0 := (lhs21a_const hU h1 hx).1
  rw [h0, add_zero] at h21
  have hk : ∀ A : ℝ, -κ * A = 0 ↔ A = 0 := fun A =>
    ⟨fun h => (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hκ), fun h => by rw [h, mul_zero]⟩
  rw [h0, h21]
  exact ⟨⟨fun h => (hk _).mp h.symm, fun h => ((hk _).mpr h).symm⟩, hk _⟩

theorem eqScalarLaw : EqScalarLaw := by
  intro U g hU hC3 hs h1 κ T hκ hfe x hx
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => by rw [h1 y hy]; norm_num
  have hC2 := C2_of_C3 hU hC3 hs hdet
  -- (16a) on U
  have hL : ∀ y ∈ U, ∀ a b, L16a g a b y = -κ * T a b y := fun y hy a b => by
    rw [L16a_eq hU hC3 hs hdet h1 hy a b, hfe y hy a b]
  have hT : ∀ a b, DifferentiableAt ℝ (T a b) x := fun a b =>
    ((L16a_d hU hC3 hs hdet hx a b).const_mul (-κ⁻¹)).congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hL y hy a b]
      field_simp)
  have hTm : ∀ l μ, DifferentiableAt ℝ (Tmix g T l μ) x := fun l μ =>
    DifferentiableAt.fun_sum fun ν _ => (inv_d hU hC2 hdet hx ν l).fun_mul (hT μ ν)
  have hScd : DifferentiableAt ℝ (fun y => ∑ σ, Tmix g T σ σ y) x :=
    DifferentiableAt.fun_sum fun σ _ => hTm σ σ
  -- the identity of (9) on U: Σ ∂²g^{αβ}/∂x_α∂x_β − κ t = −κ Σ_σ T^σ_σ
  have h9 : (fun y => ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) α β y - κ * t8b g κ y)
      =ᶠ[𝓝 x] fun y => -κ * ∑ σ, Tmix g T σ σ y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← (Nov25.eq9 U g hU hC2 hs h1 κ hκ y hy).1, ← (eq5_8b g y (hs y hy) (hdet y hy)).1 T]
    have e : ∀ i m, (g y)⁻¹ i m * L16a g i m y = -κ * ((g y)⁻¹ i m * T i m y) :=
      fun i m => by rw [hL y hy i m]; ring
    simp only [e, ← Finset.mul_sum]
    rfl
  -- (6) on U, multiplied by g^{νλ} and summed over ν: −κ T^λ_μ
  have hlhs : ∀ l μ, (fun y => ∑ ν, (g y)⁻¹ ν l * L16a g μ ν y) =ᶠ[𝓝 x] fun y => -κ * Tmix g T l μ y := by
    intro l μ
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [Tmix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by rw [hL y hy μ ν]; ring
  have ht : ∀ l μ, pd (t8a g κ l μ) l x = pd (t20a g κ l μ) l x := fun l μ =>
    pd_eq_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hx] with y hy using t8a_eq hU hC2 hs hdet hy hκ l μ) l
  have htd := fun l μ => t20a_d hU hC2 hs hdet hx κ l μ
  have key : ∀ μ, pd (fun y => ∑ σ, Tmix g T σ σ y) μ x
      = 2 * ∑ l, pd (fun y => Tmix g T l μ y + t20a g κ l μ y) l x := by
    intro μ
    have h := (Nov25.eq10 U g hU hC3 hs hdet κ hκ x hx μ).1
    simp only [fun l => pd_eq_of_eventuallyEq (hlhs l μ) l, ht, fun l => pd_const_mul (hTm l μ) (-κ) l] at h
    rw [pd_eq_of_eventuallyEq h9 μ, pd_const_mul hScd (-κ) μ, ← Finset.mul_sum] at h
    simp only [fun l => pd_add (hTm l μ) (htd l μ) l, Finset.sum_add_distrib]
    have h2 : κ * (pd (fun y => ∑ σ, Tmix g T σ σ y) μ x
        - 2 * (∑ l, pd (Tmix g T l μ) l x + ∑ l, pd (t20a g κ l μ) l x)) = 0 := by
      linear_combination 2 * h
    have h3 := (mul_eq_zero.mp h2).resolve_left hκ
    linarith
  refine ⟨key, fun h0 => ?_⟩
  have hpd0 : ∀ μ, pd (fun y => ∑ σ, Tmix g T σ σ y) μ x = 0 := fun μ => by
    rw [pd_eq_of_eventuallyEq (h := fun _ => (0 : ℝ))
      (by filter_upwards [hU.mem_nhds hx] with y hy using h0 y hy) μ, pd_const]
  have h20 : ∀ μ, ∑ l, pd (fun y => Tmix g T l μ y + t20a g κ l μ y) l x = 0 := fun μ => by
    have := key μ
    rw [hpd0 μ] at this
    linarith
  refine ⟨h20, fun σ => ?_⟩
  have hsc0 : scal g T x = 0 := by
    rw [(eq5_8b g x (hs x hx) (hdet x hx)).1 T]
    exact h0 x hx
  have h6 : ∀ i m, L16a g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x) := fun i m => by
    rw [hsc0, hL x hx i m]
    ring
  have h8 : ∑ l, pd (fun y => Tmix g T l σ y + t8a g κ l σ y) l x = 0 := by
    rw [← h20 σ]
    refine Finset.sum_congr rfl fun l _ => pd_eq_of_eventuallyEq ?_ l
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [t8a_eq hU hC2 hs hdet hy hκ l σ]
  exact ((Nov25.eq8 U g hU hC2 hs h1 κ hκ x hx σ).2 T hT h6).mp h8

/-! ## Further corollaries -/

/-- The reflection x_1 → −x_1 (Lean index 0). -/
def refl1 (z : Pt) : Pt := fun μ => (if μ = 0 then -1 else 1) * z μ

theorem jac_refl1 (y : Pt) : jac refl1 y = Matrix.diagonal fun μ => if μ = 0 then -1 else 1 := by
  ext μ a
  have h : fderiv ℝ (fun z : Pt => (if μ = 0 then (-1 : ℝ) else 1) * z μ) y
      = (if μ = 0 then (-1 : ℝ) else 1) • ContinuousLinearMap.proj μ :=
    ((hasFDerivAt_apply μ y).const_mul _).fderiv
  simp only [jac, refl1, Matrix.of_apply, pd, h]
  rw [smul_apply, ContinuousLinearMap.proj_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hμa : μ = a
  · subst hμa
    simp
  · simp [hμa]

/-- The print's "nur Transformationen von der Determinante 1" is too narrow: the reflection x_1 → −x_1 has determinant
−1 and keeps √−g = 1. `EqDet1`'s ±1 is the true condition. -/
theorem eqDet1_reflection (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (h1 : (g (refl1 y)).det = -1) :
    (gpull g refl1 y).det = -1 ∧ (jac refl1 y).det = -1 := by
  have hJ : (jac refl1 y).det = -1 := by
    rw [jac_refl1, Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num
  exact ⟨by rw [(eqDet1 g refl1 y).1, hJ, h1]; norm_num, hJ⟩

/-- `EqScalar`'s first equivalence with (21a) exactly as printed on p. 801 (∂x_α inside, `lhs21aP`). `EqScalar` itself
uses the 4 November form. -/
theorem eqScalar_printed (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (h1 : ∀ y ∈ U, (g y).det = -1) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (hκ : κ ≠ 0) (x : Pt) (hx : x ∈ U)
    (hfe : ∀ μ ν, ricci g μ ν x = -κ * T μ ν x) :
    lhs21aP g x = -κ * ∑ σ, Tmix g T σ σ x ↔ ∑ σ, Tmix g T σ σ x = 0 := by
  have h := (eqScalar U g hU hC2 hs h1 κ T hκ x hx hfe).1
  rw [(lhs21a_const hU h1 hx).1] at h
  rw [(lhs21a_const hU h1 hx).2]
  exact h

/-- "Statt der Gleichung (21a) folgt daher jetzt aus unsern Feldgleichungen das Verschwinden des Skalars" as an
implication, by the 4 November route: where √−g = 1 on U, (16b) at x and that paper's requirement (22a) at x ("Wir aber
fordern") give Σ_σ T^σ_σ = 0 at x. It is `EqScalar`'s `.2.mp`, stated as an implication. Without (22a) it is false. -/
theorem eqScalar_follows (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (h1 : ∀ y ∈ U, (g y).det = -1) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (hκ : κ ≠ 0) (x : Pt) (hx : x ∈ U)
    (hfe : ∀ μ ν, ricci g μ ν x = -κ * T μ ν x) (h22a : lhs22 g x = 0) :
    ∑ σ, Tmix g T σ σ x = 0 :=
  (eqScalar U g hU hC2 hs h1 κ T hκ x hx hfe).2.mp h22a

end Einstein1915.Nov11
