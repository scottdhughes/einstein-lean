import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs31
import EinsteinFormal.Grundlage1916.Statements32

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 16, leg 32

The seven Props of `Statements32.lean`.

* Footnote 1) of p. 807 and the Laue scalar: with T^α_σ the matrix `Tm` (row α), T_{στ} is (Tm)ᵀ g (`Tlow_mat`),
  T^{αβ} is Tm `gup (g y)` (`Tup_mat`), T is its trace (`laue_trace`), and the law (13) is T′ = J Tm J⁻¹ (`Tm_law`).
  T^α_σ = g^{ατ} T_{στ} for every invertible g, `gup` being (g⁻¹)ᵀ (leg 27's `g_gup`; `T_from_Tlow`, `Tup_from_Tlow`);
  for g symmetric T^{αβ} = g⁻¹ (T_{στ})ᵀ g⁻¹, so the two symmetries are one (`sandwich`, `Tsym_iff`); T_{στ} obeys
  (11) and T^{αβ} (9), the latter through leg 24's `gup_cov2` (`Tlow_law`, `Tup_law`); T′ = T by the cyclicity of the
  trace (`laue_law`), and T = g^{στ} T_{στ} (`laue_gup`) (`eqFootnote807`, `eqLaue807`).
* (52) ⟺ (53): `rhs53` and `rhs52` are the members λ = ½ of `rhs53lam`, `rhs52lam` (`rhs53_eq`, `rhs52_eq`); at each
  point Σ_ν g^{νσ} [(53) with λ, left minus right] is its mixed form, left minus right, through the fifth and sixth
  clauses of leg 31's `eqMixed806`, g^{νσ} T_{μν} = T^σ_μ and g^{νσ} g_{μν} = δ^σ_μ (`key_lam`); g^{νσ} being
  invertible gives the converse (`zero_of_gup_sum`, `mixed_iff_lam`, `eq53_part1`). √−g = 1 forces det g ≠ 0
  (`det_of_sqrtg`), and with √−g = 1 on the open set B_{μν} is the first row of (47) by leg 30's `eq47` (`eq53`).
* The symmetry forced by (53): the first row of (47) is symmetric where g is symmetric on an open set, through leg
  26's `chr23_symm` on a neighbourhood (`row47_symm`); then T_{μν}, and by `Tsym_iff` T^{αβ} (`eqTSymForced`).
* 25 November: leg 31's `row47_eq_L16a`, `scal g (Tlow g T) = laue T` for g symmetric (`scal_Tlow`, through leg 31's
  `gup_inv`) and leg 4's `eq6_T`; leg 28's `B44_eq_ricci` and leg 4's `eq2a_T` (`eq53Nov25`).
* "die Tensorgleichung": the λ right side obeys (11) (`rhs53lam_law`). (52) on U gives (53) at y, so B_{μν} =
  −κ(T_{μν} − ½ g_{μν} T) at y by `eq47`, so at e(y) for g′, T′ by leg 28's `eq44Tensor`; g′ is C² and symmetric (leg
  26's `g'_apply`, leg 28's `jac_contDiff2`) with √−g′ = 1 on the open set e(U), so `eq47` and `eq53_part1` there give
  (52) for g′, T′ (`eqTensorGl_part1`). The squeeze: both fields satisfy (51), the first row of (52) with T = 0, by
  leg 31's `eq51` (`sqzG_C2on`, `sqz_det_ne`, `div51_flat_sol`, `div51_sqz_sol`); ∂/∂x_α(g^{σβ} Γ^α_{μβ}) is 0 for (4)
  (`div51_flat`, through leg 31's `t49_flat`) and has trace H = 2 for `flatPull sqz` (the trace clause of
  `eqMixed806`, leg 31's `H_sqz`; `div51_sqz_trace`), while the law (13) keeps 0 (`eqTensorGl`).
* "durch das Relativitätspostulat allein nicht gerechtfertigt": B_{μν} + κ(T_{μν} − λ g_{μν} T) obeys (11) for every λ
  (`eq44Tensor`, `rhs53lam_law`); its mixed form is `mixed_iff_lam`; the two right sides differ by κ(λ − ½) δ^σ_μ T,
  which at T^α_σ = δ^α_σ (T = 4) and σ = μ forces λ = ½ (`eqNotByRelativity`).
* Further lemmas: four hypotheses shown needed, each by a witness: the symmetry of g for the third clause of
  `EqFootnote807` (the constant `Gup1`, g₁₂ = 1, g₂₁ = 0, T^α_σ its entries: T_{στ} symmetric, T^{12} = 1, T^{21} = −1;
  `Gup1_inv`, `Gup1_det`, `footnote_needs_symm_g`); det g ≠ 0 and κ ≠ 0 for the first part of `Eq53` (g ≡ 0 with T^1_1 =
  1, `eq53_needs_det`; `flatPull sqz` at κ = 0, `eq53_needs_kappa`); and the symmetry of g near the point for
  `EqTSymForced`'s first clause (leg 30's `nsG`, (row47)₁₂ = −1 and (row47)₂₁ = 0 at the origin; `row47_nsG`,
  `row47_needs_local_symm`). A third reading of "die Tensorgleichung": where √−g = 1 on an open set the residual of (52)
  is that of B_{μν} = −κ(T_{μν} − ½ g_{μν} T) with an index raised (`residual52_raised`), so, as matrices, it obeys the
  law (13), J R J⁻¹, between systems with √−g = 1 (`mixed2_conj`, `eqTensorGl_residual`). And the λ family is one
  witness: B_{μν} + a T_{μν} + b g_{μν} T + c g_{μν} obeys (11) for all a, b, c (`eqNotByRelativity_wider`).
-/

open Einstein1915.Nov4 (Pt pd pd_eq_of_eventuallyEq pd_neg)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

/-! ## Footnote 1) of p. 807 and the Laue scalar -/

/-- T^α_σ at y as a matrix, row α, column σ. -/
def Tm (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun α σ => T α σ y

theorem Tlow_mat (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) :
    (Matrix.of fun σ τ => Tlow g T σ τ y) = (Tm T y)ᵀ * g y := by
  ext σ τ
  simp only [Matrix.of_apply, Tlow, Matrix.mul_apply, Matrix.transpose_apply, Tm]
  exact Finset.sum_congr rfl fun α _ => mul_comm _ _

theorem Tup_mat (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) :
    (Matrix.of fun α β => Tup g T α β y) = Tm T y * gup (g y) := by
  ext α β
  simp only [Matrix.of_apply, Tup, Matrix.mul_apply, Tm]
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

theorem laue_trace (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) : laue T y = (Tm T y).trace := by
  simp [laue, Matrix.trace, Tm]

theorem Tm_law {T T' : Fin 4 → Fin 4 → Pt → ℝ} {y y' : Pt} {J : Matrix (Fin 4) (Fin 4) ℝ}
    (hT' : ∀ τ σ, T' τ σ y' = mixed2 J (Matrix.of fun a b => T b a y) σ τ) : Tm T' y' = J * Tm T y * J⁻¹ := by
  ext τ σ
  rw [show Tm T' y' τ σ = T' τ σ y' from rfl, hT', mixed2]
  simp only [Matrix.mul_apply, Tm, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- T^α_σ = g^{ατ} T_{στ} where det g ≠ 0 (no symmetry needed: `gup` is (g⁻¹)ᵀ). -/
theorem T_from_Tlow (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) (hd : (g y).det ≠ 0)
    (α σ : Fin 4) : T α σ y = ∑ τ, gup (g y) α τ * Tlow g T σ τ y := by
  simp only [Tlow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ β, ∑ τ, gup (g y) α τ * (g y β τ * T β σ y) = (∑ τ, g y β τ * gup (g y) α τ) * T β σ y := fun β => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun τ _ => by ring
  simp only [e, g_gup (g y) hd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem Tup_from_Tlow (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) (hd : (g y).det ≠ 0)
    (α β : Fin 4) : Tup g T α β y = ∑ σ, ∑ τ, gup (g y) σ β * gup (g y) α τ * Tlow g T σ τ y := by
  simp only [Tup]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [T_from_Tlow g T y hd α σ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by ring

theorem sandwich (G X : Matrix (Fin 4) (Fin 4) ℝ) (hU : IsUnit G.det) : G * (G⁻¹ * X * G⁻¹) * G = X := by
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul G hU, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hU, Matrix.one_mul]

theorem Tsym_iff (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) (hd : (g y).det ≠ 0)
    (hs : ∀ μ ν, g y μ ν = g y ν μ) :
    (∀ σ τ, Tlow g T σ τ y = Tlow g T τ σ y) ↔ ∀ α β, Tup g T α β y = Tup g T β α y := by
  have hU : IsUnit (g y).det := isUnit_iff_ne_zero.mpr hd
  have hGt : (g y)ᵀ = g y := by ext μ ν; exact hs ν μ
  have hM : gup (g y) = (g y)⁻¹ := by rw [gup_eq, Matrix.transpose_nonsing_inv, hGt]
  have hMt : ((g y)⁻¹)ᵀ = (g y)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGt]
  set L := Matrix.of fun σ τ => Tlow g T σ τ y with hL
  set V := Matrix.of fun α β => Tup g T α β y with hV
  have hTm : Tm T y = (g y)⁻¹ * Lᵀ := by
    rw [hL, Tlow_mat, Matrix.transpose_mul, hGt, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
  have hV2 : V = (g y)⁻¹ * Lᵀ * (g y)⁻¹ := by rw [hV, Tup_mat, hM, hTm]
  have hVt : Vᵀ = (g y)⁻¹ * L * (g y)⁻¹ := by
    rw [hV2, Matrix.transpose_mul, Matrix.transpose_mul, hMt, Matrix.transpose_transpose, Matrix.mul_assoc]
  have e1 : (∀ σ τ, Tlow g T σ τ y = Tlow g T τ σ y) ↔ Lᵀ = L :=
    ⟨fun h => by ext σ τ; exact h τ σ, fun h σ τ => (congrFun (congrFun h τ) σ)⟩
  have e2 : (∀ α β, Tup g T α β y = Tup g T β α y) ↔ Vᵀ = V :=
    ⟨fun h => by ext α β; exact h β α, fun h α β => (congrFun (congrFun h β) α)⟩
  rw [e1, e2, hVt, hV2]
  constructor
  · intro h; rw [h]
  · intro h
    have h' := congrArg (fun X => g y * X * g y) h
    simp only [sandwich _ _ hU] at h'
    exact h'.symm

theorem Tlow_law {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {T T' : Fin 4 → Fin 4 → Pt → ℝ} {y y' : Pt}
    {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : J.det ≠ 0) (hg' : g' y' = Matrix.of (cov2 J (g y)))
    (hT' : ∀ τ σ, T' τ σ y' = mixed2 J (Matrix.of fun a b => T b a y) σ τ) (σ τ : Fin 4) :
    Tlow g' T' σ τ y' = cov2 J (Matrix.of fun a b => Tlow g T a b y) σ τ := by
  have hU : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have h1 := congrFun (congrFun (Tlow_mat g' T' y') σ) τ
  simp only [Matrix.of_apply] at h1
  rw [h1, Tm_law hT', hg', Tlow_mat, cov2_eq', cov2_eq']
  show ((J * Tm T y * J⁻¹)ᵀ * (J⁻¹ᵀ * g y * J⁻¹)) σ τ = (J⁻¹ᵀ * ((Tm T y)ᵀ * g y) * J⁻¹) σ τ
  have hJJ : Jᵀ * J⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul J hU, Matrix.transpose_one]
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᵀ, hJJ, Matrix.one_mul]

theorem Tup_law {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {T T' : Fin 4 → Fin 4 → Pt → ℝ} {y y' : Pt}
    {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : J.det ≠ 0) (hg' : g' y' = Matrix.of (cov2 J (g y)))
    (hT' : ∀ τ σ, T' τ σ y' = mixed2 J (Matrix.of fun a b => T b a y) σ τ) (α β : Fin 4) :
    Tup g' T' α β y' = contra2 J (Matrix.of fun a b => Tup g T a b y) α β := by
  have hU : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have h1 := congrFun (congrFun (Tup_mat g' T' y') α) β
  simp only [Matrix.of_apply] at h1
  rw [h1, contra2_eq, Tm_law hT', hg', Tup_mat]
  show (J * Tm T y * J⁻¹ * gup (cov2 J (g y))) α β = (J * (Tm T y * gup (g y)) * Jᵀ) α β
  rw [gup_cov2 J (g y) hJ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J⁻¹ J, Matrix.nonsing_inv_mul J hU, Matrix.one_mul]

theorem laue_law {T T' : Fin 4 → Fin 4 → Pt → ℝ} {y y' : Pt} {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : J.det ≠ 0)
    (hT' : ∀ τ σ, T' τ σ y' = mixed2 J (Matrix.of fun a b => T b a y) σ τ) : laue T' y' = laue T y := by
  rw [laue_trace, laue_trace, Tm_law hT', Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ), Matrix.one_mul]

theorem eqFootnote807 : EqFootnote807 :=
  ⟨fun g T y hd => ⟨T_from_Tlow g T y hd, Tup_from_Tlow g T y hd, Tsym_iff g T y hd⟩,
    fun _ _ _ _ _ _ _ hJ hg' hT' => ⟨Tlow_law hJ hg' hT', Tup_law hJ hg' hT'⟩⟩

theorem laue_gup (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) (hd : (g y).det ≠ 0) :
    laue T y = ∑ σ, ∑ τ, gup (g y) σ τ * Tlow g T σ τ y :=
  Finset.sum_congr rfl fun σ _ => T_from_Tlow g T y hd σ σ

theorem eqLaue807 : EqLaue807 :=
  ⟨laue_gup, fun _ _ _ _ _ hJ hT' => laue_law hJ hT'⟩

/-! ## (52) and (53) -/

theorem rhs53_eq (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4) (x : Pt) :
    rhs53 g κ T μ ν x = rhs53lam g κ (1 / 2) T μ ν x := rfl

theorem rhs52_eq (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ μ : Fin 4) (x : Pt) :
    rhs52 g κ T σ μ x = rhs52lam g κ (1 / 2) T σ μ x := by
  simp only [rhs52, rhs52lam]; ring

/-- Where det G ≠ 0, Σ_ν g^{νσ} R_ν = 0 for every σ gives R = 0. -/
theorem zero_of_gup_sum {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.det ≠ 0) (R : Fin 4 → ℝ)
    (h : ∀ σ, ∑ ν, gup G ν σ * R ν = 0) (l : Fin 4) : R l = 0 := by
  have hsum : ∑ σ, G l σ * ∑ ν, gup G ν σ * R ν = R l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ ν, ∑ σ, G l σ * (gup G ν σ * R ν) = (∑ σ, G l σ * gup G ν σ) * R ν := fun ν => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ => by ring
    simp only [e, g_gup G hG, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← hsum]
  simp [h]

section Field

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}

/-- Σ_ν g^{νσ}[(53) with λ, left minus right] = (its mixed form, left minus right). -/
theorem key_lam (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) (lam : ℝ)
    (T : Fin 4 → Fin 4 → Pt → ℝ) {x : Pt} (hx : x ∈ U) (σ μ : Fin 4) :
    ∑ ν, gup (g x) ν σ * (row47 g x μ ν - rhs53lam g κ lam T μ ν x)
      = div51 g σ μ x - rhs52lam g κ lam T σ μ x := by
  have hm := eqMixed806 U g hU hC2 hs hdet x hx
  have hrel : ∑ ν, gup (g x) ν σ * row47 g x μ ν
      = div51 g σ μ x + κ * (t49 g κ σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ α, t49 g κ α α x) := by
    rw [hm.2.2.2.2.1 σ μ, ← (hm.2.2.2.2.2 κ hκ).1 σ μ]
    ring
  have hT : ∑ ν, gup (g x) ν σ * Tlow g T μ ν x = T σ μ x := by
    rw [T_from_Tlow g T x (hdet x hx) σ μ]
    exact Finset.sum_congr rfl fun ν _ => by rw [gup_symm (g x) (hs x hx) ν σ]
  have hδ : ∑ ν, gup (g x) ν σ * g x μ ν = if σ = μ then 1 else 0 := by
    have h := g_gup (g x) (hdet x hx) μ σ
    rw [show (if σ = μ then (1 : ℝ) else 0) = if μ = σ then 1 else 0 by by_cases h' : σ = μ <;> simp [h', eq_comm],
      ← h]
    exact Finset.sum_congr rfl fun ν _ => by rw [gup_symm (g x) (hs x hx) ν σ]; ring
  have hR : ∑ ν, gup (g x) ν σ * rhs53lam g κ lam T μ ν x
      = -κ * (T σ μ x - lam * laue T x * (if σ = μ then 1 else 0)) := by
    rw [← hT, ← hδ, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by simp only [rhs53lam]; ring
  rw [Finset.sum_congr rfl fun ν _ => mul_sub (gup (g x) ν σ) _ _, Finset.sum_sub_distrib, hrel, hR]
  simp only [rhs52lam]
  ring

theorem mixed_iff_lam (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) (lam : ℝ)
    (T : Fin 4 → Fin 4 → Pt → ℝ) {x : Pt} (hx : x ∈ U) :
    (∀ μ ν, row47 g x μ ν = rhs53lam g κ lam T μ ν x) ↔ ∀ σ μ, div51 g σ μ x = rhs52lam g κ lam T σ μ x := by
  constructor
  · intro h σ μ
    have h1 := key_lam hU hC2 hs hdet hκ lam T hx σ μ
    simp only [h, sub_self, mul_zero, Finset.sum_const_zero] at h1
    linarith
  · intro h μ ν
    have h0 : ∀ σ, ∑ ν, gup (g x) ν σ * (row47 g x μ ν - rhs53lam g κ lam T μ ν x) = 0 := fun σ => by
      rw [key_lam hU hC2 hs hdet hκ lam T hx σ μ, h σ μ, sub_self]
    have h1 := zero_of_gup_sum (hdet x hx) (fun ν => row47 g x μ ν - rhs53lam g κ lam T μ ν x) h0 ν
    linarith

theorem eq53_part1 (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0) {κ : ℝ} (hκ : κ ≠ 0)
    (T : Fin 4 → Fin 4 → Pt → ℝ) {x : Pt} (hx : x ∈ U) :
    (∀ σ μ, div51 g σ μ x = rhs52 g κ T σ μ x) ↔ ∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x := by
  simp only [rhs52_eq, rhs53_eq]
  exact (mixed_iff_lam hU hC2 hs hdet hκ (1 / 2) T hx).symm

theorem C2at (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) {x : Pt} (hx : x ∈ U) :
    ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) x := fun μ ν => (hC2 μ ν).contDiffAt (hU.mem_nhds hx)

end Field

theorem det_of_sqrtg {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (h1 : sqrtg g x = 1) : (g x).det ≠ 0 := by
  intro h0
  simp [sqrtg, h0] at h1

theorem rhs52_zero (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (x : Pt) (σ μ : Fin 4) :
    rhs52 g κ (fun _ _ _ => 0) σ μ x
      = -κ * (t49 g κ σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ α, t49 g κ α α x) := by
  simp [rhs52, laue]

theorem eq53 : Eq53 := by
  refine ⟨fun U g hU hC2 hs hdet κ hκ T x hx => eq53_part1 hU hC2 hs hdet hκ T hx,
    fun U g hU hC2 hs κ hκ T => ⟨⟨fun h x hx => ?_, fun h x hx => ?_⟩, ⟨fun h x hx => ?_, fun h x hx => ?_⟩⟩,
    fun g κ x => ⟨rhs52_zero g κ x, fun μ ν => by simp [rhs53, Tlow, laue]⟩⟩
  · have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => det_of_sqrtg (h y hy).2
    exact ⟨(eq53_part1 hU hC2 hs hdet hκ T hx).1 (h x hx).1, (h x hx).2⟩
  · have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => det_of_sqrtg (h y hy).2
    exact ⟨(eq53_part1 hU hC2 hs hdet hκ T hx).2 (h x hx).1, (h x hx).2⟩
  · have hU1 : ∀ z ∈ U, sqrtg g z = 1 := fun z hz => (h z hz).2
    refine ⟨fun μ ν => ?_, (h x hx).2⟩
    rw [eq47.1 g U x hU hx hU1 hs (C2at hU hC2 hx)]
    exact (h x hx).1 μ ν
  · have hU1 : ∀ z ∈ U, sqrtg g z = 1 := fun z hz => (h z hz).2
    refine ⟨fun μ ν => ?_, (h x hx).2⟩
    rw [← eq47.1 g U x hU hx hU1 hs (C2at hU hC2 hx)]
    exact (h x hx).1 μ ν

/-! ## The symmetry forced by (53) -/

theorem row47_symm {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {x : Pt} (hU : IsOpen U) (hx : x ∈ U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (μ ν : Fin 4) : row47 g x μ ν = row47 g x ν μ := by
  have hpd : ∀ α, pd (fun z => Gam45 g μ ν α z) α x = pd (fun z => Gam45 g ν μ α z) α x := fun α =>
    pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => by
      simp only [Gam45, chr23_symm hU hz hs μ ν α]) α
  unfold row47
  rw [Finset.sum_congr rfl fun α _ => hpd α]
  arith_congr
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _

theorem eqTSymForced : EqTSymForced := by
  intro U g x hU hx hs
  refine ⟨row47_symm hU hx hs, fun hd κ hκ T h => ?_⟩
  have hTl : ∀ μ ν, Tlow g T μ ν x = Tlow g T ν μ x := fun μ ν => by
    have e := row47_symm hU hx hs μ ν
    rw [h μ ν, h ν μ] at e
    simp only [rhs53, hs x hx μ ν] at e
    have e2 := mul_left_cancel₀ (neg_ne_zero.mpr hκ) e
    linarith
  exact ⟨hTl, (Tsym_iff g T x hd (hs x hx)).1 hTl⟩

/-! ## (53) and the 25 November paper -/

theorem scal_Tlow {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hs : ∀ μ ν, g x μ ν = g x ν μ) (hd : (g x).det ≠ 0)
    (T : Fin 4 → Fin 4 → Pt → ℝ) : Einstein1915.Nov25.scal g (Tlow g T) x = laue T x := by
  rw [laue_gup g T x hd]
  simp only [Einstein1915.Nov25.scal]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by rw [gup_inv hs ρ σ]

theorem eq53Nov25 : Eq53Nov25 := by
  refine ⟨fun U g hU hs hdet κ T x hx => ?_, fun U g hU hC2 hs hdet κ T x hx => ?_⟩
  · have h1 : (∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x)
        ↔ ∀ i m, Einstein1915.Nov4.L16a g i m x
            = -κ * (Tlow g T i m x - 1 / 2 * g x i m * Einstein1915.Nov25.scal g (Tlow g T) x) := by
      simp only [row47_eq_L16a hU hs hx, rhs53, scal_Tlow (hs x hx) (hdet x hx)]
    refine ⟨h1, fun hκ => ?_⟩
    rw [h1]
    have h6 := Einstein1915.Nov25.eq6_T U g hU hs hdet κ hκ x hx
    refine ⟨fun h => h6.2 (Tlow g T) h, fun h i m => ?_⟩
    have hsc : Einstein1915.Nov25.scal g (Tlow g T) x = Einstein1915.Nov25.scal g (Einstein1915.Nov25.T6 g κ) x := by
      simp only [Einstein1915.Nov25.scal, h]
    rw [h i m, hsc]
    exact h6.1 i m
  · have h1 : (∀ μ ν, B44 g x μ ν = rhs53 g κ T μ ν x)
        ↔ ∀ i m, Einstein1915.Nov4.ricci g i m x
            = -κ * (Tlow g T i m x - 1 / 2 * g x i m * Einstein1915.Nov25.scal g (Tlow g T) x) := by
      simp only [B44_eq_ricci hU hC2 hs hdet hx, rhs53, scal_Tlow (hs x hx) (hdet x hx)]
    refine ⟨h1, fun hκ => ?_⟩
    rw [h1]
    have h2 := Einstein1915.Nov25.eq2a_T U g hU hs hdet κ hκ x hx
    refine ⟨fun h => h2.2 (Tlow g T) h, fun h i m => ?_⟩
    have hsc : Einstein1915.Nov25.scal g (Tlow g T) x
        = Einstein1915.Nov25.scal g (Einstein1915.Nov25.T2a g κ) x := by
      simp only [Einstein1915.Nov25.scal, h]
    rw [h i m, hsc]
    exact h2.1 i m

/-! ## "die Tensorgleichung" -/

theorem rhs53lam_law {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {T T' : Fin 4 → Fin 4 → Pt → ℝ} {y y' : Pt}
    {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : J.det ≠ 0) (hg' : g' y' = Matrix.of (cov2 J (g y)))
    (hT' : ∀ τ σ, T' τ σ y' = mixed2 J (Matrix.of fun a b => T b a y) σ τ) (κ lam : ℝ) (μ ν : Fin 4) :
    rhs53lam g' κ lam T' μ ν y' = cov2 J (Matrix.of fun a b => rhs53lam g κ lam T a b y) μ ν := by
  simp only [rhs53lam, Tlow_law hJ hg' hT', laue_law hJ hT', hg', Matrix.of_apply, cov2]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem eqTensorGl_part1 : ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ) (e : Pt ≃ Pt)
    (U : Set Pt) (κ : ℝ),
    ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) → (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) →
    (∀ z τ σ, T' τ σ (e z) = mixed2 (jac e z) (Matrix.of fun a b => T b a z) σ τ) →
    IsOpen U → κ ≠ 0 → (∀ y ∈ U, (∀ σ μ, div51 g σ μ y = rhs52 g κ T σ μ y) ∧ sqrtg g y = 1) →
    (∀ y ∈ U, sqrtg g' (e y) = 1) →
    ∀ y ∈ U, ∀ σ μ, div51 g' σ μ (e y) = rhs52 g' κ T' σ μ (e y) := by
  intro g g' T T' e U κ he he' hg' hC hs hd hT' hU hκ h52 hU1' y hy
  have he2 : ContDiff ℝ 2 e := he.of_le (by norm_num)
  have he2' : ContDiff ℝ 2 e.symm := he'.of_le (by norm_num)
  have hJ := det_jac_ne e he2 he2' y
  set V := e.symm ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage he'.continuous
  have hyV : e y ∈ V := by simp [hV, hy]
  have hV1 : ∀ w ∈ V, sqrtg g' w = 1 := fun w hw => by
    have := hU1' (e.symm w) hw
    rwa [e.apply_symm_apply] at this
  have hs' : ∀ w μ ν, g' w μ ν = g' w ν μ := fun w α β => by
    rw [g'_apply he2 he2' hg', g'_apply he2 he2' hg', Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun κ _ => by rw [hs (e.symm w) ν κ]; ring
  have hg'C : ∀ α β, ContDiff ℝ 2 (fun w => g' w α β) := fun α β => by
    have h : (fun w => g' w α β)
        = fun w => ∑ κ, ∑ ν, jac e.symm w κ α * jac e.symm w ν β * g (e.symm w) κ ν :=
      funext fun w => g'_apply he2 he2' hg' w α β
    rw [h]
    exact ContDiff.sum fun κ _ => ContDiff.sum fun ν _ =>
      ((jac_contDiff2 he' κ α).mul (jac_contDiff2 he' ν β)).mul ((hC κ ν).comp he2')
  have hdet' : ∀ w ∈ V, (g' w).det ≠ 0 := fun w hw => det_of_sqrtg (hV1 w hw)
  have hU1 : ∀ z ∈ U, sqrtg g z = 1 := fun z hz => (h52 z hz).2
  have hC2U : ∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U := fun μ ν => (hC μ ν).contDiffOn
  have h53 := (eq53_part1 hU hC2U (fun z _ => hs z) (fun z _ => hd z) hκ T hy).1 (h52 y hy).1
  have hB : ∀ μ ν, B44 g y μ ν = rhs53 g κ T μ ν y := fun μ ν => by
    rw [eq47.1 g U y hU hy hU1 (fun z _ => hs z) (C2at hU hC2U hy)]; exact h53 μ ν
  have hB' : ∀ μ ν, B44 g' (e y) μ ν = rhs53 g' κ T' μ ν (e y) := fun μ ν => by
    rw [eq44Tensor g g' e y he he' hg' hC hs hd μ ν, rhs53_eq, rhs53lam_law hJ (hg' y) (hT' y) κ (1 / 2) μ ν]
    arith_congr
    ext a b
    simp only [Matrix.of_apply, hB a b, rhs53_eq]
  have hC2V : ∀ μ ν, ContDiffOn ℝ 2 (fun z => g' z μ ν) V := fun μ ν => (hg'C μ ν).contDiffOn
  have h53' : ∀ μ ν, row47 g' (e y) μ ν = rhs53 g' κ T' μ ν (e y) := fun μ ν => by
    rw [← eq47.1 g' V (e y) hVo hyV hV1 (fun w _ => hs' w) (C2at hVo hC2V hyV)]; exact hB' μ ν
  exact (eq53_part1 hVo hC2V (fun w _ => hs' w) hdet' hκ T' hyV).2 h53'

theorem sqzG_C2on : ∀ μ ν, ContDiffOn ℝ 2 (fun z => flatPull sqz z μ ν) Set.univ :=
  fun μ ν => ((sqzG_smooth μ ν).of_le (by norm_num)).contDiffOn

theorem sqz_det_ne (z : Pt) : (flatPull sqz z).det ≠ 0 := by rw [sqzG_det]; norm_num

theorem div51_flat_sol {κ : ℝ} (hκ : κ ≠ 0) (z : Pt) (σ μ : Fin 4) :
    div51 flatMetric σ μ z = rhs52 flatMetric κ (fun _ _ _ => 0) σ μ z := by
  rw [rhs52_zero]
  exact ((eq51.1 Set.univ flatMetric isOpen_univ (fun μ ν => contDiffOn_const) (fun z _ => flat_symm z)
    (fun z _ => flat_det z) κ hκ z trivial).2 (row47_flat z)) σ μ

theorem div51_sqz_sol {κ : ℝ} (hκ : κ ≠ 0) (z : Pt) (σ μ : Fin 4) :
    div51 (flatPull sqz) σ μ z = rhs52 (flatPull sqz) κ (fun _ _ _ => 0) σ μ z := by
  rw [rhs52_zero]
  exact ((eq51.1 Set.univ (flatPull sqz) isOpen_univ sqzG_C2on (fun z _ => sqzG_symm z)
    (fun z _ => sqz_det_ne z) κ hκ z trivial).2 (row47_sqz z)) σ μ

theorem div51_flat (z : Pt) (σ μ : Fin 4) : div51 flatMetric σ μ z = 0 := by
  rw [div51_flat_sol one_ne_zero z σ μ, rhs52_zero]
  simp [t49_flat]

theorem div51_sqz_trace (z : Pt) : ∑ σ, div51 (flatPull sqz) σ σ z = 2 := by
  have hm := eqMixed806 Set.univ (flatPull sqz) isOpen_univ sqzG_C2on (fun z _ => sqzG_symm z)
    (fun z _ => sqz_det_ne z) z trivial
  have hH := (hm.2.2.2.2.2 1 one_ne_zero).2
  rw [H_sqz] at hH
  simp only [fun σ => div51_sqz_sol (κ := 1) one_ne_zero z σ σ, rhs52_zero]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ↓reduceIte, Nat.cast_ofNat] at *
  linarith

theorem eqTensorGl : EqTensorGl := by
  refine ⟨eqTensorGl_part1, sqrtg_flat, sqrtg_sqz,
    fun κ hκ z σ μ => ⟨div51_flat_sol hκ z σ μ, div51_sqz_sol hκ z σ μ⟩, div51_flat, div51_sqz_trace, fun h => ?_⟩
  have h2 := div51_sqz_trace (sqz.symm 0)
  rw [Finset.sum_congr rfl fun σ _ => h 0 σ σ] at h2
  simp [mixed2, div51_flat] at h2

/-! ## "durch das Relativitätspostulat allein nicht gerechtfertigt" -/

theorem eqNotByRelativity : EqNotByRelativity := by
  refine ⟨fun g g' T T' e y κ lam he he' hg' hC hs hd hT' μ ν => ?_,
    fun U g hU hC2 hs hdet κ hκ lam T x hx => mixed_iff_lam hU hC2 hs hdet hκ lam T hx,
    fun g κ lam hκ => ⟨fun h => ?_, fun h T x σ μ => ?_⟩⟩
  · have hJ := det_jac_ne e (he.of_le (by norm_num)) (he'.of_le (by norm_num)) y
    rw [eq44Tensor g g' e y he he' hg' hC hs hd μ ν, rhs53lam_law hJ (hg' y) (hT' y) κ lam μ ν]
    simp only [cov2, Matrix.of_apply, mul_sub, ← Finset.sum_sub_distrib]
  · have h0 := h (fun a b _ => if a = b then 1 else 0) 0 0 0
    simp only [rhs52lam, rhs52, laue, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h0
    have h1 := mul_left_cancel₀ (neg_ne_zero.mpr hκ) h0
    norm_num at h1
    linarith
  · subst h
    exact (rhs52_eq g κ T σ μ x).symm

/-! ## Further lemmas -/

/-- A nonsymmetric metric: the identity with G₀₁ = 1 (Einstein's g₁₂ = 1, g₂₁ = 0); det 1. -/
def Gup1 : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

def Gup1Inv : Matrix (Fin 4) (Fin 4) ℝ := !![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem Gup1_inv : Gup1⁻¹ = Gup1Inv :=
  Matrix.inv_eq_left_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Gup1, Gup1Inv, Matrix.mul_apply, Fin.sum_univ_four])

theorem Gup1_det : Gup1.det = 1 := by
  simp [Gup1, Matrix.det_succ_row_zero, Fin.sum_univ_succ]

/-- For `EqFootnote807`: the symmetry of g cannot be dropped from its third clause. For the constant metric `Gup1` and
T^α_σ its own entries, T_{στ} = Tᵀ g is symmetric while T^{αβ} has T^{12} = 1, T^{21} = −1. -/
theorem footnote_needs_symm_g : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt),
    (g y).det ≠ 0 → ((∀ σ τ, Tlow g T σ τ y = Tlow g T τ σ y) ↔ ∀ α β, Tup g T α β y = Tup g T β α y) := by
  intro h
  have hL : ∀ σ τ, Tlow (fun _ => Gup1) (fun α σ _ => Gup1 α σ) σ τ 0
      = Tlow (fun _ => Gup1) (fun α σ _ => Gup1 α σ) τ σ 0 := by
    intro σ τ; fin_cases σ <;> fin_cases τ <;> simp [Tlow, Gup1, Fin.sum_univ_four]
  have h1 := (h (fun _ => Gup1) (fun α σ _ => Gup1 α σ) 0 (by rw [Gup1_det]; norm_num)).1 hL 0 1
  simp only [Tup, gup_apply, Gup1_inv] at h1
  simp [Gup1, Gup1Inv, Fin.sum_univ_four] at h1
  norm_num at h1

/-- For `Eq53`: the hypothesis det g ≠ 0 cannot be dropped from its first part. For g ≡ 0, κ = 1 and T^α_σ with the
single entry T^1_1 = 1, the first row of (53) holds (both sides 0) and that of (52) does not (∂/∂x_α(g^{σβ} Γ^α_{μβ}) =
0, the right side −½ at σ = μ = 1). -/
theorem eq53_needs_det : ¬ ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ x ∈ U,
      ((∀ σ μ, div51 g σ μ x = rhs52 g κ T σ μ x) ↔ ∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x) := by
  intro h
  have hg : gup (0 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by ext μ ν; simp [gup_apply]
  have hGam : ∀ μ ν τ z, Gam45 (fun _ : Pt => (0 : Matrix (Fin 4) (Fin 4) ℝ)) μ ν τ z = 0 := by
    intro μ ν τ z; simp [Gam45, chr23, hg]
  have hpd0 : ∀ (c : Fin 4) (x : Pt), pd (fun _ : Pt => (0 : ℝ)) c x = 0 := fun c x => pd_const' 0 c x
  have h1 := (h Set.univ (fun _ => 0) isOpen_univ (fun _ _ => contDiffOn_const) (fun _ _ _ _ => rfl) 1 one_ne_zero
    (fun α σ _ => if α = 0 ∧ σ = 0 then 1 else 0) 0 trivial).2
    (fun μ ν => by simp [row47, rhs53, Tlow, hGam, hpd0]) 0 0
  simp [div51, rhs52, t49, gdu, H47a, hGam, hg, laue, hpd0] at h1
  norm_num at h1

/-- For `Eq53`: the hypothesis κ ≠ 0 cannot be dropped from its first part. For `flatPull sqz`, κ = 0 and T = 0, both
right sides are 0; the first row of (47) is 0 everywhere, while ∂/∂x_α(g^{σβ} Γ^α_{μβ}) has trace 2. -/
theorem eq53_needs_kappa : ¬ ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) → ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ x ∈ U,
      ((∀ σ μ, div51 g σ μ x = rhs52 g κ T σ μ x) ↔ ∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x) := by
  intro h
  have h1 := (h Set.univ (flatPull sqz) isOpen_univ sqzG_C2on (fun z _ => sqzG_symm z) (fun z _ => sqz_det_ne z) 0
    (fun _ _ _ => 0) 0 trivial).2 (fun μ ν => by simp [rhs53, row47_sqz])
  have h2 := div51_sqz_trace 0
  rw [Finset.sum_congr rfl fun σ _ => h1 σ σ] at h2
  simp [rhs52] at h2

theorem row47_nsG (μ ν : Fin 4) : row47 nsG 0 μ ν = -∑ α, pd (nsChr μ ν α) α 0 := by
  have h0 : ∀ μ ν α, nsChr μ ν α 0 = 0 := by intro μ ν α; simp [nsChr]
  simp only [row47, pd_neg, Gam45, chr23_nsG, h0, neg_zero, mul_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_neg_distrib]

/-- For `EqTSymForced`: the symmetry of g on an open set around x cannot be weakened to symmetry at x. Leg 30's `nsG`
(C^∞, g = −1 everywhere, symmetric at the origin only) has (row47)₁₂ = −1 and (row47)₂₁ = 0 there. -/
theorem row47_needs_local_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), (∀ μ ν, g x μ ν = g x ν μ) →
    (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) x) → (g x).det < 0 → ∀ μ ν, row47 g x μ ν = row47 g x ν μ := by
  intro h
  have hs : ∀ μ ν, nsG 0 μ ν = nsG 0 ν μ := fun μ ν => by fin_cases μ <;> fin_cases ν <;> simp [nsG]
  have hC : ∀ μ ν, ContDiffAt ℝ 2 (fun z => nsG z μ ν) 0 := fun μ ν => by
    fin_cases μ <;> fin_cases ν <;> simp [nsG] <;> fun_prop
  have := h nsG 0 hs hC (by rw [nsG_det]; norm_num) 0 1
  rw [row47_nsG, row47_nsG] at this
  simp [pd_nsChr0] at this

/-- A third reading of "die Tensorgleichung": where g is C² and symmetric with √−g = 1 on an open set U and κ ≠ 0, the
residual of the first row of (52) is the residual of B_{μν} = −κ(T_{μν} − ½ g_{μν} T) with its second index raised by
g^{νσ}. -/
theorem residual52_raised {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (h1 : ∀ y ∈ U, sqrtg g y = 1) {κ : ℝ} (hκ : κ ≠ 0) (T : Fin 4 → Fin 4 → Pt → ℝ) {x : Pt} (hx : x ∈ U)
    (σ μ : Fin 4) :
    div51 g σ μ x - rhs52 g κ T σ μ x = ∑ ν, gup (g x) ν σ * (B44 g x μ ν - rhs53 g κ T μ ν x) := by
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => det_of_sqrtg (h1 y hy)
  rw [rhs52_eq, ← key_lam hU hC2 hs hdet hκ (1 / 2) T hx σ μ]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [eq47.1 g U x hU hx h1 hs (C2at hU hC2 hx) μ ν, rhs53_eq]

/-- The law (13) in matrix form: for A with the upper index first (row), `mixed2 J Aᵀ` is J A J⁻¹. -/
theorem mixed2_conj (J A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) :
    mixed2 J (Matrix.of fun a b => A b a) σ τ = (J * A * J⁻¹) τ σ := by
  simp only [mixed2, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- A third reading of "die Tensorgleichung", as a law: under the hypotheses of the first part of `EqTensorGl` (those of
leg 28's `Eq44Tensor`, T′ the law (13) of T, √−g = 1 on U and at its image), the residual of the first row of (52),
∂/∂x_α(g^{σβ} Γ^α_{μβ}) + κ[(t^σ_μ + T^σ_μ) − ½ δ^σ_μ (t + T)], obeys the law of mixed tensors (13) at every point of U,
although neither of its two terms does (`EqTensorGl`). -/
theorem eqTensorGl_residual (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ) (e : Pt ≃ Pt)
    (U : Set Pt) (κ : ℝ) (he : ContDiff ℝ 3 e) (he' : ContDiff ℝ 3 e.symm)
    (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) (hC : ∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν))
    (hs : ∀ z μ ν, g z μ ν = g z ν μ) (hd : ∀ z, (g z).det ≠ 0)
    (hT' : ∀ z τ σ, T' τ σ (e z) = mixed2 (jac e z) (Matrix.of fun a b => T b a z) σ τ)
    (hU : IsOpen U) (hκ : κ ≠ 0) (h1 : ∀ y ∈ U, sqrtg g y = 1) (h1' : ∀ y ∈ U, sqrtg g' (e y) = 1) :
    ∀ y ∈ U, ∀ σ τ, div51 g' τ σ (e y) - rhs52 g' κ T' τ σ (e y)
      = mixed2 (jac e y) (Matrix.of fun a b => div51 g b a y - rhs52 g κ T b a y) σ τ := by
  intro y hy σ τ
  have he2 : ContDiff ℝ 2 e := he.of_le (by norm_num)
  have he2' : ContDiff ℝ 2 e.symm := he'.of_le (by norm_num)
  have hJ := det_jac_ne e he2 he2' y
  have hUJ : IsUnit (jac e y).det := isUnit_iff_ne_zero.mpr hJ
  set V := e.symm ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage he'.continuous
  have hyV : e y ∈ V := by simp [hV, hy]
  have hV1 : ∀ w ∈ V, sqrtg g' w = 1 := fun w hw => by
    have := h1' (e.symm w) hw
    rwa [e.apply_symm_apply] at this
  have hs' : ∀ w μ ν, g' w μ ν = g' w ν μ := fun w α β => by
    rw [g'_apply he2 he2' hg', g'_apply he2 he2' hg', Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun κ _ => by rw [hs (e.symm w) ν κ]; ring
  have hg'C : ∀ α β, ContDiff ℝ 2 (fun w => g' w α β) := fun α β => by
    have h : (fun w => g' w α β)
        = fun w => ∑ κ, ∑ ν, jac e.symm w κ α * jac e.symm w ν β * g (e.symm w) κ ν :=
      funext fun w => g'_apply he2 he2' hg' w α β
    rw [h]
    exact ContDiff.sum fun κ _ => ContDiff.sum fun ν _ =>
      ((jac_contDiff2 he' κ α).mul (jac_contDiff2 he' ν β)).mul ((hC κ ν).comp he2')
  have hC2U : ∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U := fun μ ν => (hC μ ν).contDiffOn
  have hC2V : ∀ μ ν, ContDiffOn ℝ 2 (fun z => g' z μ ν) V := fun μ ν => (hg'C μ ν).contDiffOn
  set J := jac e y with hJdef
  set C := gup (g y) with hCdef
  set X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => B44 g y μ ν - rhs53 g κ T μ ν y with hX
  have hX' : ∀ μ ν, B44 g' (e y) μ ν - rhs53 g' κ T' μ ν (e y) = (J⁻¹ᵀ * X * J⁻¹) μ ν := fun μ ν => by
    rw [← cov2_eq']
    exact eqNotByRelativity.1 g g' T T' e y κ (1 / 2) he he' hg' hC hs hd hT' μ ν
  have hC' : gup (g' (e y)) = J * C * Jᵀ := by
    rw [hg' y]; exact gup_cov2 J (g y) hJ
  have hR : ∀ σ μ, div51 g σ μ y - rhs52 g κ T σ μ y = (X * C)ᵀ σ μ := fun σ μ => by
    rw [residual52_raised hU hC2U (fun z _ => hs z) h1 hκ T hy σ μ, Matrix.transpose_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun ν _ => by rw [hX, Matrix.of_apply]; ring
  have hR' : div51 g' τ σ (e y) - rhs52 g' κ T' τ σ (e y) = (J⁻¹ᵀ * X * J⁻¹ * (J * C * Jᵀ))ᵀ τ σ := by
    rw [residual52_raised hVo hC2V (fun w _ => hs' w) hV1 hκ T' hyV τ σ, Matrix.transpose_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun ν _ => by rw [hC', hX' σ ν]; ring
  have hM : Matrix.of (fun a b => div51 g b a y - rhs52 g κ T b a y) = Matrix.of fun a b => ((X * C)ᵀ) b a := by
    ext a b; simp only [Matrix.of_apply, hR]
  have key : (J⁻¹ᵀ * X * J⁻¹ * (J * C * Jᵀ))ᵀ = J * (X * C)ᵀ * J⁻¹ := by
    have h2 : J⁻¹ᵀ * X * J⁻¹ * (J * C * Jᵀ) = J⁻¹ᵀ * (X * C) * Jᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc J⁻¹ J, Matrix.nonsing_inv_mul J hUJ, Matrix.one_mul]
    rw [h2]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hR', hM, mixed2_conj, key]

/-- The λ family is one witness, not the classification of the covariant right sides. For all constants a, b, c,
B_{μν} + a T_{μν} + b g_{μν} T + c g_{μν} obeys the law (11) under the hypotheses of leg 28's `Eq44Tensor` with T′ the
law (13) of T; the λ family is a = κ, b = −κλ, c = 0, and c ≠ 0 is the cosmological term. -/
theorem eqNotByRelativity_wider (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ) (e : Pt ≃ Pt)
    (y : Pt) (p q r : ℝ) (he : ContDiff ℝ 3 e) (he' : ContDiff ℝ 3 e.symm)
    (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) (hC : ∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν))
    (hs : ∀ z μ ν, g z μ ν = g z ν μ) (hd : ∀ z, (g z).det ≠ 0)
    (hT' : ∀ z τ σ, T' τ σ (e z) = mixed2 (jac e z) (Matrix.of fun a b => T b a z) σ τ) (μ ν : Fin 4) :
    B44 g' (e y) μ ν + p * Tlow g' T' μ ν (e y) + q * g' (e y) μ ν * laue T' (e y) + r * g' (e y) μ ν
      = cov2 (jac e y) (Matrix.of fun a b => B44 g y a b + p * Tlow g T a b y + q * g y a b * laue T y + r * g y a b)
          μ ν := by
  have hJ := det_jac_ne e (he.of_le (by norm_num)) (he'.of_le (by norm_num)) y
  rw [eq44Tensor g g' e y he he' hg' hC hs hd μ ν, Tlow_law hJ (hg' y) (hT' y), laue_law hJ (hT' y), hg' y]
  simp only [cov2, Matrix.of_apply]
  simp only [mul_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Einstein1916.Grundlage
