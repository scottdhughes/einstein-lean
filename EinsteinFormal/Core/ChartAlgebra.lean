import EinsteinFormal.Core.WaveLift

/-!
# Volume and wave-harmonic coordinates to finite order: the algebra

Four variables, `B` a symmetric invertible real matrix, `□ = Σ Bⁱʲ ∂ᵢ∂ⱼ`. For polynomials `σ`, `bʲᵏ`, `Hˡ` (the Taylor polynomials of
`√(det g/det g(0))`, of the inverse metric and of `gʲᵏΓˡⱼₖ`, `Γ` the usual Christoffel symbols, in a chart with `dg(0) = 0`, and
`B = b(0)`) this file prepares, and `EinsteinFormal.Core.ChartPolynomial` completes, the solution of

  `det(∂F) − σ = 0` up to degree `n + 2`,   `Σ bʲᵏ ∂ⱼ∂ₖFⁱ − Σ Hˡ ∂ₗFⁱ = 0` up to degree `n + 1`

by a polynomial map `F = id + O(3)`, if the two lowest compatibility conditions `div H₁ = □σ₂`, `div H₂ = □σ₃` hold and there is a residual
field `V` (no terms of degree below 3, `div V = 0`, `□V = 0`) such that `⟨V, V⟩` vanishes in the degrees `2, …, n` and `W ↦ ⟨V, W⟩` takes the
residual fields `W` onto the polynomials in these degrees (`exists_chart_polynomial`). Here `⟨V, W⟩ = Σ Bⁱʲ ∂ᵢ∂ₗVᵏ ∂ⱼ∂ₖWˡ` (`pairing`).
-/

namespace EinsteinCore.Wave

open MvPolynomial Finset

/-! ## A small solution of a perturbed system -/

/-- A polynomial system `c_t + (quadratic part) + k r_t(k, c) = 0` has a solution with `k > 0`. -/
theorem small_solution {J : Type*} [Fintype J] (q : J → J → J → ℝ) (r : J → MvPolynomial (Option J) ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∃ c : J → ℝ, ∀ t, c t + ∑ i, ∑ j, q t i j * (c i * c j) + k * eval (fun o => o.elim k c) (r t) = 0 := by
  let v : ℝ × (J → ℝ) → Option J → ℝ := fun z o => o.elim z.1 z.2
  let f : ℝ × (J → ℝ) → ℝ × (J → ℝ) := fun z => (z.1, fun t => z.2 t + ∑ i, ∑ j, q t i j * (z.2 i * z.2 j) + z.1 * eval (v z) (r t))
  let L : ℝ × (J → ℝ) →L[ℝ] ℝ × (J → ℝ) := (ContinuousLinearMap.fst ℝ ℝ (J → ℝ)).prod
    (ContinuousLinearMap.pi fun t => (ContinuousLinearMap.proj t).comp (ContinuousLinearMap.snd ℝ ℝ (J → ℝ))
      + eval (v 0) (r t) • ContinuousLinearMap.fst ℝ ℝ (J → ℝ))
  have hv : ∀ o, ContDiff ℝ 1 fun z => v z o := by
    rintro (_ | j)
    · exact contDiff_fst
    · exact (contDiff_apply ℝ (fun _ : J => ℝ) j).comp contDiff_snd
  have hr : ∀ t, HasStrictFDerivAt (fun z => eval (v z) (r t)) (fderiv ℝ (fun z => eval (v z) (r t)) 0) 0 := fun t => by
    have h : ContDiff ℝ 1 fun z => eval (v z) (r t) := by
      have h1 : ContDiff ℝ 1 fun x : Option J → ℝ => eval x (r t) :=
        (AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℝ) (r t)).contDiff
      exact h1.comp (contDiff_pi.2 hv)
    exact h.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  have h2 : ∀ i, HasStrictFDerivAt (fun z : ℝ × (J → ℝ) => z.2 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (J → ℝ))) 0 := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ (J → ℝ))).hasStrictFDerivAt
  have hf : HasStrictFDerivAt f L 0 := by
    refine hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_pi.2 fun t => ?_)
    have h3 := ((h2 t).add (HasStrictFDerivAt.fun_sum fun i _ => HasStrictFDerivAt.fun_sum fun j _ =>
      ((h2 i).mul (h2 j)).const_mul (q t i j) : HasStrictFDerivAt (fun z : ℝ × (J → ℝ) => ∑ i, ∑ j, q t i j * (z.2 i * z.2 j)) _ 0)).add
      (hasStrictFDerivAt_fst.mul (hr t))
    refine h3.congr_fderiv ?_
    ext z <;> simp
  have hL : L.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ⟨(y.1, fun t => y.2 t - eval (v 0) (r t) * y.1), ?_⟩
    refine Prod.ext rfl (funext fun t => ?_)
    simp [L]
  have h0 : f 0 = 0 := by
    refine Prod.ext rfl (funext fun t => ?_)
    simp [f]
  have hm := hf.map_nhds_eq_of_surj hL
  rw [h0] at hm
  have hS : Set.range f ∈ nhds (0 : ℝ × (J → ℝ)) := by rw [← hm]; exact Filter.mem_map.2 (Filter.univ_mem' fun z => ⟨z, rfl⟩)
  have hc : Filter.Tendsto (fun k : ℝ => ((k, 0) : ℝ × (J → ℝ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨k, hk, hk0⟩ := ((hc.eventually hS).and self_mem_nhdsWithin).exists
  obtain ⟨⟨k', c⟩, hz⟩ := hk
  have h4 : k' = k := congrArg Prod.fst hz
  subst h4
  exact ⟨k', hk0, c, fun t => congrFun (congrArg Prod.snd hz) t⟩

/-! ## The ideal of polynomials without terms of degree `< a` -/

section ord

variable {ι R : Type*} [CommRing R]

/-- The polynomials all of whose terms have degree at least `a`. -/
def ordI (ι R : Type*) [CommRing R] (a : ℕ) : Ideal (MvPolynomial ι R) where
  carrier := {p | ∀ m : ι →₀ ℕ, m.degree < a → p.coeff m = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {p r} hp hr m hm => by rw [AddMonoidAlgebra.coeff_add, add_apply, hp m hm, hr m hm, add_zero]
  smul_mem' := fun p r hr m hm => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    have : x.2.degree < a := by have := congrArg Finsupp.degree hx; rw [map_add] at this; omega
    rw [hr _ this, mul_zero]

theorem mem_ordI {a : ℕ} {p : MvPolynomial ι R} : p ∈ ordI ι R a ↔ ∀ m : ι →₀ ℕ, m.degree < a → p.coeff m = 0 := Iff.rfl

theorem ordI_mono {a b : ℕ} (h : a ≤ b) : ordI ι R b ≤ ordI ι R a := fun _ hp m hm => hp m (hm.trans_le h)

theorem mul_mem_ordI {a b c : ℕ} (hc : c ≤ a + b) {p r : MvPolynomial ι R} (hp : p ∈ ordI ι R a) (hr : r ∈ ordI ι R b) :
    p * r ∈ ordI ι R c := by
  classical
  intro m hm
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h := congrArg Finsupp.degree hx; rw [map_add] at h
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hp _ h1, zero_mul]
  · rw [hr _ (by omega), mul_zero]

theorem pderiv_mem_ordI {a b : ℕ} (hb : b + 1 ≤ a) {p : MvPolynomial ι R} (hp : p ∈ ordI ι R a) (i : ι) : pderiv i p ∈ ordI ι R b := by
  intro m hm
  rw [coeff_pderiv, hp _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]

theorem map_mem_ordI {S : Type*} [CommRing S] (φ : R →+* S) {a : ℕ} {p : MvPolynomial ι R} (hp : p ∈ ordI ι R a) :
    MvPolynomial.map φ p ∈ ordI ι S a := fun m hm => by rw [coeff_map, hp m hm, map_zero]

theorem homogeneous_mem_ordI {a n : ℕ} (h : a ≤ n) {p : MvPolynomial ι R} (hp : p.IsHomogeneous n) : p ∈ ordI ι R a :=
  fun _ hm => hp.coeff_eq_zero (by omega)

theorem hc_pderiv (d : ℕ) (i : ι) (p : MvPolynomial ι R) : homogeneousComponent d (pderiv i p) = pderiv i (homogeneousComponent (d + 1) p) := by
  ext m
  rw [coeff_homogeneousComponent, coeff_pderiv, coeff_pderiv, coeff_homogeneousComponent, map_add Finsupp.degree, Finsupp.degree_single]
  by_cases h : m.degree = d <;> simp [h]

variable [Fintype ι]

theorem hc_box (B : Matrix ι ι R) (d : ℕ) (p : MvPolynomial ι R) :
    homogeneousComponent d (box B p) = box B (homogeneousComponent (d + 2) p) := by
  simp only [box_apply, map_sum, homogeneousComponent_C_mul, hc_pderiv]

theorem hc_dv (d : ℕ) (W : ι → MvPolynomial ι R) :
    homogeneousComponent d (dv W) = dv fun i => homogeneousComponent (d + 1) (W i) := by
  simp only [dv_apply, map_sum, hc_pderiv]

/-! ## The bilinear forms -/

omit [CommRing R] in
theorem sum4_comm {M : Type*} [AddCommMonoid M] (f : ι → ι → ι → ι → M) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  calc _ = ∑ i, ∑ a, ∑ b, ∑ j, f i j a b := sum_congr rfl fun i _ => by
        rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm

/-- `tr(DV · DW) = Σ ∂ⱼVⁱ ∂ᵢWʲ`. -/
noncomputable def trForm (V W : ι → MvPolynomial ι R) : MvPolynomial ι R := ∑ i, ∑ j, pderiv j (V i) * pderiv i (W j)

/-- `⟨V, W⟩ = Σ Bⁱʲ ∂ᵢ∂ₗVᵏ ∂ⱼ∂ₖWˡ`. -/
noncomputable def pairing (B : Matrix ι ι R) (V W : ι → MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ i, ∑ j, C (B i j) * ∑ k, ∑ l, pderiv i (pderiv l (V k)) * pderiv j (pderiv k (W l))

/-- `□ tr(DV · DW) = 2⟨V, W⟩` if `□V = 0` and `□W = 0`. -/
theorem box_trForm {B : Matrix ι ι R} (hB : B.IsSymm) {V W : ι → MvPolynomial ι R} (hV : ∀ i, box B (V i) = 0)
    (hW : ∀ i, box B (W i) = 0) : box B (trForm V W) = 2 * pairing B V W := by
  have e : ∀ i j, box B (pderiv j (V i) * pderiv i (W j))
      = 2 * ∑ a, ∑ b, C (B a b) * (pderiv a (pderiv j (V i)) * pderiv b (pderiv i (W j))) := by
    intro i j
    rw [box_mul hB, ← pderiv_box, ← pderiv_box, hV, hW, map_zero, map_zero, mul_zero, mul_zero, zero_add, zero_add]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [gr, mul_sum]; exact sum_congr rfl fun b _ => by ring
  simp only [trForm, map_sum, e, ← mul_sum]
  congr 1
  calc _ = ∑ a, ∑ b, ∑ i, ∑ j, C (B a b) * (pderiv a (pderiv j (V i)) * pderiv b (pderiv i (W j))) := by
        rw [← sum4_comm]
    _ = _ := by simp only [pairing, mul_sum]

theorem trForm_comm (V W : ι → MvPolynomial ι R) : trForm V W = trForm W V := by
  rw [trForm, sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

end ord

/-! ## Fields with prescribed divergence and `□` in a range of degrees -/

section direction

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K] {G B : Matrix ι ι K}

theorem exists_field (hG : G.IsSymm) (hB : B.IsSymm) (hBG : B * G = 1) (hD : 3 ≤ Fintype.card ι) (N : ℕ) (q : MvPolynomial ι K)
    (T : ι → MvPolynomial ι K)
    (h : ∀ d, 4 ≤ d → d ≤ N → box B (homogeneousComponent d q) = dv fun i => homogeneousComponent (d - 1) (T i)) :
    ∃ U : ι → MvPolynomial ι K, (∀ i, U i ∈ ordI ι K 5) ∧
      (∀ m : ι →₀ ℕ, 4 ≤ m.degree → m.degree ≤ N → (dv U).coeff m = q.coeff m) ∧
      ∀ i, ∀ m : ι →₀ ℕ, 3 ≤ m.degree → m.degree + 1 ≤ N → (box B (U i)).coeff m = (T i).coeff m := by
  have h1 : ∀ d : ℕ, ∃ U : ι → MvPolynomial ι K, 4 ≤ d → d ≤ N → (∀ i, (U i).IsHomogeneous (d + 1)) ∧ dv U = homogeneousComponent d q ∧
      ∀ i, box B (U i) = homogeneousComponent (d - 1) (T i) := by
    intro d
    by_cases hd : 4 ≤ d ∧ d ≤ N
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      obtain ⟨U, hU⟩ := (exists_dv_box_iff hG hB hBG hD (homogeneousComponent_isHomogeneous (e + 1) q)
        (fun i => homogeneousComponent_isHomogeneous e (T i))).2 (h _ hd.1 hd.2)
      exact ⟨U, fun _ _ => hU⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hd⟩
  choose U hU using h1
  refine ⟨∑ d ∈ Icc 4 N, U d, fun i => ?_, fun m hm hN => ?_, fun i m hm hN => ?_⟩
  · rw [Finset.sum_apply]
    refine Ideal.sum_mem _ fun d hd => ?_
    rw [mem_Icc] at hd
    exact homogeneous_mem_ordI (by omega) ((hU d hd.1 hd.2).1 i)
  · rw [map_sum, sum_congr rfl fun d hd => (hU d (mem_Icc.1 hd).1 (mem_Icc.1 hd).2).2.1, coeff_sum]
    simp only [coeff_homogeneousComponent]
    rw [sum_ite_eq, ite_eq_left (mem_Icc.2 ⟨hm, hN⟩)]
  · rw [Finset.sum_apply, map_sum, sum_congr rfl fun d hd => (hU d (mem_Icc.1 hd).1 (mem_Icc.1 hd).2).2.2 i, coeff_sum]
    simp only [coeff_homogeneousComponent]
    rw [sum_eq_single (m.degree + 1), ite_eq_left (by omega)]
    · intro d hd hne; rw [mem_Icc] at hd; rw [ite_eq_right (by omega)]
    · intro h2; exact absurd (mem_Icc.2 ⟨by omega, hN⟩) h2

/-- The residual fields: no terms of degree below 3, `div = 0`, `□ = 0`. -/
def Residual (B : Matrix ι ι K) (V : ι → MvPolynomial ι K) : Prop := (∀ i, V i ∈ ordI ι K 3) ∧ dv V = 0 ∧ ∀ i, box B (V i) = 0

/-- `W ↦ ⟨V, W⟩` reaches every polynomial in the degrees `2, …, n` from the residual fields. -/
def PairingOnto (B : Matrix ι ι K) (n : ℕ) (V : ι → MvPolynomial ι K) : Prop :=
  ∀ p : MvPolynomial ι K, ∃ W, Residual B W ∧ ∀ m : ι →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → (pairing B V W).coeff m = p.coeff m

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem hc_congr {d : ℕ} {p q : MvPolynomial ι K} (h : ∀ m : ι →₀ ℕ, m.degree = d → p.coeff m = q.coeff m) :
    homogeneousComponent d p = homogeneousComponent d q := by
  ext m; rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
  split_ifs with hm
  · exact h m hm
  · rfl

/-- For every right-hand side `(p, T)` a residual `W` and a field `U` with `div U − tr(DV·DW) = p` in the degrees `4, …, n + 2` and
`□U = T` in the degrees `3, …, n + 1`. -/
theorem exists_direction (hG : G.IsSymm) (hB : B.IsSymm) (hBG : B * G = 1) (hD : 3 ≤ Fintype.card ι) {n : ℕ} {V : ι → MvPolynomial ι K}
    (hV : Residual B V) (hS : PairingOnto B n V) (p : MvPolynomial ι K) (T : ι → MvPolynomial ι K) :
    ∃ W U : ι → MvPolynomial ι K, Residual B W ∧ (∀ i, U i ∈ ordI ι K 5) ∧
      (∀ m : ι →₀ ℕ, 4 ≤ m.degree → m.degree ≤ n + 2 → (dv U - trForm V W).coeff m = p.coeff m) ∧
      ∀ i, ∀ m : ι →₀ ℕ, 3 ≤ m.degree → m.degree ≤ n + 1 → (box B (U i)).coeff m = (T i).coeff m := by
  obtain ⟨W, hW, hp⟩ := hS (C (1 / 2) * (dv T - box B p))
  obtain ⟨U, h5, h1, h2⟩ := exists_field hG hB hBG hD (n + 2) (p + trForm V W) T (by
    intro d hd hN
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    rw [← hc_box, map_add, box_trForm hB hV.2.2 hW.2.2, show e + 2 - 1 = e + 1 by omega, ← hc_dv]
    refine hc_congr fun m hm => ?_
    have h3 := hp m (by omega) (by omega)
    have e2 : (2 : MvPolynomial ι K) = C 2 := (map_ofNat C 2).symm
    rw [AddMonoidAlgebra.coeff_add, add_apply, e2, coeff_C_mul, h3, coeff_C_mul, AddMonoidAlgebra.coeff_sub, sub_apply]; ring)
  refine ⟨W, U, hW, h5, fun m hm hN => ?_, fun i m hm hN => h2 i m hm (by omega)⟩
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, h1 m hm hN, AddMonoidAlgebra.coeff_add, add_apply]; ring

end direction

/-! ## The two equations in powers of the scale -/

section expand

/-- The sum of the principal `2 × 2` minors. -/
def e2 {A : Type*} [CommRing A] (M : Matrix (Fin 4) (Fin 4) A) : A :=
  (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) + (M 0 0 * M 3 3 - M 0 3 * M 3 0)
    + (M 1 1 * M 2 2 - M 1 2 * M 2 1) + (M 1 1 * M 3 3 - M 1 3 * M 3 1) + (M 2 2 * M 3 3 - M 2 3 * M 3 2)

/-- A principal `3 × 3` minor. -/
def m3 {A : Type*} [CommRing A] (M : Matrix (Fin 4) (Fin 4) A) (a b c : Fin 4) : A :=
  M a a * (M b b * M c c - M b c * M c b) - M a b * (M b a * M c c - M b c * M c a) + M a c * (M b a * M c b - M b b * M c a)

theorem det_one_add_smul4 {A : Type*} [CommRing A] (M : Matrix (Fin 4) (Fin 4) A) (k : A) :
    (1 + k • M).det = 1 + k * M.trace + k ^ 2 * e2 M + k ^ 3 * (m3 M 0 1 2 + m3 M 0 1 3 + m3 M 0 2 3 + m3 M 1 2 3 + k * M.det) := by
  simp only [Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three, Fin.sum_univ_four, Matrix.trace, Matrix.diag, e2, m3,
    Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, Matrix.one_apply, Fin.succAbove, Fin.succ, Fin.castSucc]
  simp
  ring

theorem e2_add_smul {A : Type*} [CommRing A] (N P : Matrix (Fin 4) (Fin 4) A) (k : A) :
    e2 (N + k • P) = e2 N + k * (N.trace * P.trace - (N * P).trace + k * e2 P) := by
  simp only [e2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem two_e2 {A : Type*} [CommRing A] (N : Matrix (Fin 4) (Fin 4) A) : 2 * e2 N = N.trace ^ 2 - (N * N).trace := by
  simp only [e2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]; ring

variable {R : Type*} [CommRing R]

/-- The matrix `∂ⱼFⁱ`. -/
noncomputable def DM (F : Fin 4 → MvPolynomial (Fin 4) R) : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  Matrix.of fun i j => pderiv j (F i)

theorem DM_apply (F : Fin 4 → MvPolynomial (Fin 4) R) (i j : Fin 4) : DM F i j = pderiv j (F i) := rfl

theorem trace_DM (F : Fin 4 → MvPolynomial (Fin 4) R) : (DM F).trace = dv F := by simp [Matrix.trace, DM, dv_apply]

theorem trace_DM_mul (V W : Fin 4 → MvPolynomial (Fin 4) R) : (DM V * DM W).trace = trForm V W := by
  simp [Matrix.trace, DM, trForm, Matrix.mul_apply]

theorem e2_mem {M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R)} (h : ∀ i j, M i j ∈ ordI (Fin 4) R 2) : e2 M ∈ ordI (Fin 4) R 4 := by
  have h2 : ∀ i j k l, M i j * M k l ∈ ordI (Fin 4) R 4 := fun i j k l => mul_mem_ordI (by omega) (h i j) (h k l)
  simp only [e2]
  repeat' first | apply Ideal.add_mem | apply Ideal.sub_mem | apply h2

theorem m3_mem {M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R)} (h : ∀ i j, M i j ∈ ordI (Fin 4) R 2) (a b c : Fin 4) :
    m3 M a b c ∈ ordI (Fin 4) R 4 := by
  have h2 : ∀ i j k l, M i j * M k l ∈ ordI (Fin 4) R 4 := fun i j k l => mul_mem_ordI (by omega) (h i j) (h k l)
  have h3 : ∀ i j k l i' j' k' l', M i j * M k l - M i' j' * M k' l' ∈ ordI (Fin 4) R 2 := fun _ _ _ _ _ _ _ _ =>
    Ideal.sub_mem _ (ordI_mono (by omega) (h2 _ _ _ _)) (ordI_mono (by omega) (h2 _ _ _ _))
  have h4 : ∀ x y i j k l i' j' k' l', M x y * (M i j * M k l - M i' j' * M k' l') ∈ ordI (Fin 4) R 4 := fun x y _ _ _ _ _ _ _ _ =>
    mul_mem_ordI (by omega) (h x y) (h3 _ _ _ _ _ _ _ _)
  exact Ideal.add_mem _ (Ideal.sub_mem _ (h4 _ _ _ _ _ _ _ _ _ _) (h4 _ _ _ _ _ _ _ _ _ _)) (h4 _ _ _ _ _ _ _ _ _ _)

theorem det_mem {M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R)} (h : ∀ i j, M i j ∈ ordI (Fin 4) R 2) : M.det ∈ ordI (Fin 4) R 4 := by
  rw [Matrix.det_apply]
  refine Ideal.sum_mem _ fun s _ => ?_
  rw [Fin.prod_univ_four]
  have : M (s 0) 0 * M (s 1) 1 * M (s 2) 2 * M (s 3) 3 ∈ ordI (Fin 4) R 4 := by
    rw [mul_assoc]; exact Ideal.mul_mem_right _ _ (mul_mem_ordI (by omega) (h _ _) (h _ _))
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h1 | h1 <;> rw [h1]
  · simpa using this
  · simpa using this

variable {k half : R} {V U A3 A4 : Fin 4 → MvPolynomial (Fin 4) R}

/-- `id + k V + k² (A₃ + U) + k³ A₄`. -/
noncomputable def chartF (k : R) (V U A3 A4 : Fin 4 → MvPolynomial (Fin 4) R) (i : Fin 4) : MvPolynomial (Fin 4) R :=
  X i + C k * V i + C k ^ 2 * (A3 i + U i) + C k ^ 3 * A4 i

theorem volume_expand (hh : 2 * half = 1) (hV : ∀ i, V i ∈ ordI (Fin 4) R 3) (hU : ∀ i, U i ∈ ordI (Fin 4) R 5)
    (h3 : ∀ i, A3 i ∈ ordI (Fin 4) R 3) (h4 : ∀ i, A4 i ∈ ordI (Fin 4) R 3) (dV : dv V = 0) {ρ : MvPolynomial (Fin 4) R}
    (hρ : ρ ∈ ordI (Fin 4) R 4) :
    ∃ r ∈ ordI (Fin 4) R 4, (DM (chartF k V U A3 A4)).det - (1 + C k ^ 2 * dv A3 + C k ^ 3 * dv A4 + C k ^ 4 * ρ)
      = C k ^ 2 * (dv U - C half * trForm V V) + C k ^ 3 * r := by
  set P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) := DM (A3 + U) + (C k : MvPolynomial (Fin 4) R) • DM A4 with hP
  set M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) := DM V + (C k : MvPolynomial (Fin 4) R) • P with hM
  have e : DM (chartF k V U A3 A4) = 1 + (C k : MvPolynomial (Fin 4) R) • M := by
    ext1 i j
    simp only [hM, hP, Matrix.add_apply, Matrix.smul_apply, DM_apply, chartF, map_add, smul_eq_mul, ← C_pow, pderiv_C_mul, Pi.add_apply,
      pderiv_X, Matrix.one_apply, Pi.single_apply, eq_comm]
    simp only [C_pow]; ring
  have mP : ∀ i j, P i j ∈ ordI (Fin 4) R 2 := fun i j => by
    refine Ideal.add_mem _ (pderiv_mem_ordI le_rfl (Ideal.add_mem _ (h3 i) (ordI_mono (by omega) (hU i))) j) ?_
    exact Ideal.mul_mem_left _ _ (pderiv_mem_ordI le_rfl (h4 i) j)
  have mV : ∀ i j, DM V i j ∈ ordI (Fin 4) R 2 := fun i j => pderiv_mem_ordI le_rfl (hV i) j
  have mM : ∀ i j, M i j ∈ ordI (Fin 4) R 2 := fun i j => Ideal.add_mem _ (mV i j) (Ideal.mul_mem_left _ _ (mP i j))
  have t0 : (DM V).trace = 0 := by rw [trace_DM, dV]
  have t1 : M.trace = C k * (dv A3 + dv U) + C k ^ 2 * dv A4 := by
    rw [hM, hP, Matrix.trace_add, t0, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, trace_DM, trace_DM, map_add]
    simp only [smul_eq_mul]; ring
  have t2 : e2 (DM V) = -(C half * trForm V V) := by
    have h1 := two_e2 (DM V)
    rw [t0, trace_DM_mul] at h1
    have h2 : (C half * 2 : MvPolynomial (Fin 4) R) = 1 := by rw [← map_ofNat C 2, ← C_mul, mul_comm, hh, C_1]
    linear_combination (C half) * h1 - (e2 (DM V)) * h2
  refine ⟨-(DM V * P).trace + C k * e2 P + (m3 M 0 1 2 + m3 M 0 1 3 + m3 M 0 2 3 + m3 M 1 2 3 + C k * M.det) - C k * ρ, ?_, ?_⟩
  · refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 ?_) (Ideal.mul_mem_left _ _ (e2_mem mP)))
      (Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ (det_mem mM)))) (Ideal.mul_mem_left _ _ hρ)
    · refine Ideal.sum_mem _ fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Ideal.sum_mem _ fun j _ => mul_mem_ordI (by omega) (mV i j) (mP j i)
    · exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (m3_mem mM _ _ _) (m3_mem mM _ _ _)) (m3_mem mM _ _ _)) (m3_mem mM _ _ _)
  · rw [e, det_one_add_smul4, t1, hM, e2_add_smul, ← hM, t0, t2]; ring

/-- `Σ bʲᵏ ∂ⱼ∂ₖFⁱ − Σ Hˡ ∂ₗFⁱ`. -/
noncomputable def harmOp (F : Fin 4 → MvPolynomial (Fin 4) R) (b : Fin 4 → Fin 4 → MvPolynomial (Fin 4) R)
    (H : Fin 4 → MvPolynomial (Fin 4) R) (i : Fin 4) : MvPolynomial (Fin 4) R :=
  ∑ j, ∑ l, b j l * pderiv j (pderiv l (F i)) - ∑ l, H l * pderiv l (F i)

theorem harmonic_expand {B : Matrix (Fin 4) (Fin 4) R} (hV : ∀ i, V i ∈ ordI (Fin 4) R 3) (hU : ∀ i, U i ∈ ordI (Fin 4) R 5)
    (h3 : ∀ i, A3 i ∈ ordI (Fin 4) R 3) (h4 : ∀ i, A4 i ∈ ordI (Fin 4) R 3) (bV : ∀ i, box B (V i) = 0)
    {b' : Fin 4 → Fin 4 → MvPolynomial (Fin 4) R} (hb : ∀ j l, b' j l ∈ ordI (Fin 4) R 2) {ρ : Fin 4 → MvPolynomial (Fin 4) R}
    (hρ : ∀ i, ρ i ∈ ordI (Fin 4) R 3) (m1 : ∀ i, box B (A3 i) ∈ ordI (Fin 4) R 1) (m2 : ∀ i, box B (A4 i) ∈ ordI (Fin 4) R 1) (i : Fin 4) :
    ∃ r ∈ ordI (Fin 4) R 3, harmOp (chartF k V U A3 A4) (fun j l => C (B j l) + C k ^ 2 * b' j l)
        (fun l => C k ^ 2 * box B (A3 l) + C k ^ 3 * box B (A4 l) + C k ^ 4 * ρ l) i = C k ^ 2 * box B (U i) + C k ^ 3 * r := by
  set Z : Fin 4 → MvPolynomial (Fin 4) R := fun l => pderiv l (V i) + C k * pderiv l (A3 i + U i) + C k ^ 2 * pderiv l (A4 i) with hZ
  have mZ : ∀ l, Z l ∈ ordI (Fin 4) R 2 := fun l =>
    Ideal.add_mem _ (Ideal.add_mem _ (pderiv_mem_ordI le_rfl (hV i) l)
      (Ideal.mul_mem_left _ _ (pderiv_mem_ordI le_rfl (Ideal.add_mem _ (h3 i) (ordI_mono (by omega) (hU i))) l)))
      (Ideal.mul_mem_left _ _ (pderiv_mem_ordI le_rfl (h4 i) l))
  have e1 : ∀ l, pderiv l (chartF k V U A3 A4 i) = (if l = i then 1 else 0) + C k * Z l := fun l => by
    simp only [hZ, chartF, map_add, ← C_pow, pderiv_C_mul, pderiv_X, Pi.single_apply, eq_comm]; simp only [C_pow]; ring
  have e2' : ∀ j l, pderiv j (pderiv l (chartF k V U A3 A4 i)) = C k * pderiv j (Z l) := fun j l => by
    rw [e1, map_add, pderiv_C_mul]; split_ifs <;> simp
  have e3 : box B (chartF k V U A3 A4 i) = C k ^ 2 * (box B (A3 i) + box B (U i)) + C k ^ 3 * box B (A4 i) := by
    simp only [chartF, map_add, ← C_pow, box_C_mul, bV, box_X]; ring
  refine ⟨∑ j, ∑ l, b' j l * pderiv j (Z l) - ∑ l, (box B (A3 l) + C k * box B (A4 l) + C k ^ 2 * ρ l) * Z l - C k * ρ i, ?_, ?_⟩
  · refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sum_mem _ fun j _ => Ideal.sum_mem _ fun l _ => ?_) (Ideal.sum_mem _ fun l _ => ?_))
      (Ideal.mul_mem_left _ _ (hρ i))
    · exact mul_mem_ordI (by omega) (hb j l) (pderiv_mem_ordI le_rfl (mZ l) j)
    · exact mul_mem_ordI (by omega) (Ideal.add_mem _ (Ideal.add_mem _ (m1 l) (Ideal.mul_mem_left _ _ (m2 l)))
        (Ideal.mul_mem_left _ _ (ordI_mono (by omega) (hρ l)))) (mZ l)
  · have s1 : ∑ j, ∑ l, (C (B j l) + C k ^ 2 * b' j l) * pderiv j (pderiv l (chartF k V U A3 A4 i))
        = box B (chartF k V U A3 A4 i) + C k ^ 3 * ∑ j, ∑ l, b' j l * pderiv j (Z l) := by
      rw [box_apply]
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
      rw [e2']; ring
    have s2 : ∑ l, (C k ^ 2 * box B (A3 l) + C k ^ 3 * box B (A4 l) + C k ^ 4 * ρ l) * pderiv l (chartF k V U A3 A4 i)
        = (C k ^ 2 * box B (A3 i) + C k ^ 3 * box B (A4 i) + C k ^ 4 * ρ i)
          + C k ^ 3 * ∑ l, (box B (A3 l) + C k * box B (A4 l) + C k ^ 2 * ρ l) * Z l := by
      have s3 : ∀ l, (C k ^ 2 * box B (A3 l) + C k ^ 3 * box B (A4 l) + C k ^ 4 * ρ l) * pderiv l (chartF k V U A3 A4 i)
          = (if l = i then C k ^ 2 * box B (A3 l) + C k ^ 3 * box B (A4 l) + C k ^ 4 * ρ l else 0)
            + C k ^ 3 * ((box B (A3 l) + C k * box B (A4 l) + C k ^ 2 * ρ l) * Z l) := fun l => by
        rw [e1]; split_ifs <;> ring
      rw [sum_congr rfl fun l _ => s3 l, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ i), mul_sum]
    rw [harmOp, s1, s2, e3]; ring

end expand

end EinsteinCore.Wave
