import EinsteinFormal.Nov1915.Statements80i
import EinsteinFormal.Nov1915.Chart80i
import EinsteinFormal.Nov1915.Linear80i
import EinsteinFormal.Nov1915.Wave80i

/-!
# Proofs: √−g constant and Σ_μν g^{μν} Γ^α_μν zero to a higher order at a point, leg 80i

Proves `ChartStage`, `ChartStageApprox` and `ChartStageFour` of `EinsteinFormal.Nov1915.Statements80i`. One direction is leg 80h's
`coordThirdFlat`, as the coordinates of `Chart m` with m ≥ 3 are among those of the third order (`Chart.third`). For the other, B = c B₁ with
B₁ = P diag(−1, −1, −1, 1) Pᵀ; the factor c does not matter (`Residual.smul`, `pairingOnto_smul`). Normal coordinates of the second degree
after a linear substitution give g^{μν} = B₁ and vanishing first derivatives at the point (`exists_normalM`); there `exists_chart` applies;
and the linear substitution P leads to g_μν = diag(−1, −1, −1, 1) without disturbing the rest (`linear_change`).
`chartIff_three` compares the definitions with leg 80h: `ChartIff 3` is `CoordThirdFlat`.
-/

namespace Einstein1915.Nov25
open Einstein1915.Nov4 Einstein1915.Nov11 Einstein1916.Hamilton Filter Topology Set EinsteinCore.Jet EinsteinCore.Wave

/-! ## Derivatives of any order -/

/-- `Flat` in terms of `pdl`. -/
theorem flat_iff_pdl : ∀ {k : ℕ} {f : Pt → ℝ} {x : Pt}, Flat k f x ↔ ∀ l : List (Fin 4), l.length < k → pdl l f x = 0
  | 0, _, _ => ⟨fun _ l h => absurd h (by omega), fun _ => trivial⟩
  | k + 1, f, x => by
    constructor
    · rintro ⟨h0, h1⟩ l hl
      cases l with
      | nil => exact h0
      | cons c l => exact flat_iff_pdl.1 (h1 c) l (by simpa using hl)
    · intro h
      exact ⟨h [] (by simp), fun a => flat_iff_pdl.2 fun l hl => h (a :: l) (by simpa using hl)⟩

theorem flat_sub_iff {k : ℕ} {f : Pt → ℝ} {x : Pt} {c : ℝ} (hc : f x = c) :
    Flat (k + 1) (fun z => f z - c) x ↔ ∀ l : List (Fin 4), 1 ≤ l.length → l.length ≤ k → pdl l f x = 0 := by
  have e : ∀ a, dd (fun z => f z - c) a = dd f a := fun a => by funext z; simp only [dd, fderiv_sub_const]
  constructor
  · rintro ⟨-, h⟩ l h1 h2
    cases l with
    | nil => simp at h1
    | cons a l => exact flat_iff_pdl.1 (e a ▸ h a) l (by simpa using h2)
  · intro h
    exact ⟨by beta_reduce; rw [hc, sub_self], fun a => by rw [e a]; exact flat_iff_pdl.2 fun l hl => h (a :: l) (by simp) (by simpa using hl)⟩

/-- For m ≥ 3 the coordinates of `Chart m` are coordinates of `CoordThirdFlat`. -/
theorem Chart.third {m : ℕ} (hm : 3 ≤ m) {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (h : Chart m U g x) : Chart 3 U g x := by
  obtain ⟨V, φ, y₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨V, φ, y₀, h1, h2, h3, h4, h5, fun a => (h6 a).of_le (by exact_mod_cast (by omega : 3 + 1 ≤ m + 1)), h7, h8, h9,
    fun l l1 l2 => h10 l l1 (l2.trans hm), fun α l hl => h11 α l (lt_of_lt_of_le hl hm)⟩

/-- `Chart 3` written out. -/
theorem chart_three {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} : Chart 3 U g x ↔
    ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
        (∀ a, ContDiffOn ℝ 4 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
        gpull g φ y₀ = Matrix.diagonal ![-1, -1, -1, 1] ∧
        (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) ∧
        (∀ a, pd (fun y => (gpull g φ y).det) a y₀ = 0) ∧
        (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) ∧
        (∀ a b c, pd3 (fun y => (gpull g φ y).det) a b c y₀ = 0) ∧
        (∀ α, conG (gpull g φ) α y₀ = 0) ∧
        (∀ α c, pd (conG (gpull g φ) α) c y₀ = 0) ∧
        (∀ α c d, pd2 (conG (gpull g φ) α) c d y₀ = 0) := by
  constructor
  · rintro ⟨V, φ, y₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨V, φ, y₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun a => h10 [a] (by simp) (by simp), fun a b => h10 [a, b] (by simp) (by simp),
      fun a b c => h10 [a, b, c] (by simp) (by simp), fun α => h11 α [] (by simp), fun α c => h11 α [c] (by simp),
      fun α c d => h11 α [c, d] (by simp)⟩
  · rintro ⟨V, φ, y₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, d1, d2, d3, k0, k1, k2⟩
    refine ⟨V, φ, y₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun l l1 l2 => ?_, fun α l hl => ?_⟩
    · match l, l1, l2 with
      | [a], _, _ => exact d1 a
      | [a, b], _, _ => exact d2 a b
      | [a, b, c], _, _ => exact d3 a b c
      | _ :: _ :: _ :: _ :: _, _, h => exact absurd h (by simp)
    · match l, hl with
      | [], _ => exact k0 α
      | [c], _ => exact k1 α c
      | [c, d], _ => exact k2 α c d
      | _ :: _ :: _ :: _, h => exact absurd h (by simp)

/-- The definitions of this leg at m = 3 are leg 80h's statement. -/
theorem chartIff_three : ChartIff 3 ↔ CoordThirdFlat := by
  constructor
  · intro h U g hU hC hs hd x hx hL
    exact chart_three.symm.trans (h U g hU hC hs hd x hx hL)
  · intro h U g hU hC hs hd x hx hL
    exact chart_three.trans (h U g hU hC hs hd x hx hL)

/-! ## The coordinates of `Chart` -/

theorem eta_sq : Matrix.diagonal sg * Matrix.diagonal sg = 1 := by
  rw [Matrix.diagonal_mul_diagonal, show (fun i => sg i * sg i) = fun _ => 1 from funext sg_sq, Matrix.diagonal_one]

/-- From a field with the two properties to the coordinates, for every metric of the signature. -/
theorem chart_of_field {n : ℕ} (hn : 2 ≤ n) {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : Sig B) {V : Fin 4 → MvPolynomial (Fin 4) ℝ}
    (hV : Residual B V) (ha : ∀ m : Fin 4 →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → (pairing B V V).coeff m = 0) (hb : PairingOnto B n V)
    {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg : Fld (n + 2 : ℕ) g U) {x : Pt} (hx : x ∈ U) (hL : Lor (g x))
    (hG0 : scal g (ricci g) x = 0) (hG1 : ∀ c, pd (scal g (ricci g)) c x = 0) : Chart (n + 2) U g x := by
  obtain ⟨c, P, hc, hP, hBP⟩ := hB
  obtain ⟨A, hA, hAg⟩ := hL
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hPu
  have hPP' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hPu
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)
  have hM : (A⁻¹ * P⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hA) (inv_ne_zero hP)
  have hg3 := fld3_of hn hg
  obtain ⟨V₁, φ₁, a₁, z₁, e₁, m₁, k₁⟩ := exists_normalM (fld_two hg3) hx hM (k := n + 3) (by omega)
  have G₁ : gpull g φ₁ 0 = (P⁻¹).transpose * Matrix.diagonal sg * P⁻¹ := by
    rw [m₁, hAg, flat0]
    calc _ = (P⁻¹).transpose * (A * A⁻¹).transpose * Matrix.diagonal sg * (A * A⁻¹) * P⁻¹ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hAA]; simp
  have f₁ : Fld (n + 2 : ℕ) (gpull g φ₁) V₁ := Adm.fld (by omega) hg a₁
  have i₁ : (gpull g φ₁ 0)⁻¹ = c⁻¹ • B := by
    refine Matrix.inv_eq_right_inv ?_
    rw [G₁, hBP, smul_smul, inv_mul_cancel₀ hc, one_smul]
    calc _ = (P⁻¹).transpose * (Matrix.diagonal sg * (P⁻¹ * P) * Matrix.diagonal sg) * P.transpose := by
            show _ * (P * Matrix.diagonal sg * P.transpose) = _
            simp only [Matrix.mul_assoc]
      _ = (P * P⁻¹).transpose := by rw [hPP, Matrix.mul_one, eta_sq, Matrix.mul_one, Matrix.transpose_mul]
      _ = 1 := by rw [hPP', Matrix.transpose_one]
  have φ4 : ∀ i, ContDiffOn ℝ 4 (fun z => φ₁ z i) V₁ := fun i => (a₁.2.2.2.1 i).of_le (by exact_mod_cast (by omega : 4 ≤ n + 3))
  have s₁ : scal (gpull g φ₁) (ricci (gpull g φ₁)) =ᶠ[𝓝 0] fun y => scal g (ricci g) (φ₁ y) := by
    filter_upwards [a₁.1.mem_nhds z₁] with z hz using scal_gpull3 hg3 a₁.1 a₁.2.1 φ4 a₁.2.2.2.2 hz
  obtain ⟨V₂, φ₂, o₂, z₂, e₂, t₂, j₂, c₂, d₂, m₂, k₂, D₂, K₂⟩ := exists_chart hn f₁ z₁ k₁ (by rw [s₁.self_of_nhds]; beta_reduce; rw [e₁]; exact hG0)
    (fun l => by
      rw [pd_eq_of_eventuallyEq s₁ l, pd_chain (a₁.diff (by omega) z₁) (by rw [e₁]; exact scal_diff hg3 hx), e₁]
      simp only [hG1, mul_zero, Finset.sum_const_zero])
    (V := V) (by rw [i₁]; exact hV.smul _)
    (fun m m1 m2 => by rw [i₁, pairing_smul, MvPolynomial.coeff_C_mul, ha m m1 m2, mul_zero])
    (by rw [i₁]; exact pairingOnto_smul hb (inv_ne_zero hc))
  have a₂ : Adm (n + 3) φ₂ V₂ V₁ := ⟨o₂, t₂, j₂, c₂, d₂⟩
  have f₂ : Fld (n + 2 : ℕ) (gpull (gpull g φ₁) φ₂) V₂ := Adm.fld (by omega) f₁ a₂
  obtain ⟨m₃, k₃, D₃, K₃⟩ := linear_change f₂ z₂ k₂ (by rw [m₂]; exact D₂) K₂ hP
  obtain ⟨V₃, z₃, a₃⟩ := adm_near (k := n + 3) (by omega) (φ := fun z => P.mulVec z) (fun a => mulVec_contDiff P a) o₂
    (by rw [Matrix.mulVec_zero]; exact z₂) (by rw [Einstein1915.Nov18.jac_mulVec]; exact hP)
  obtain ⟨b₁, q₁⟩ := a₁.comp (by omega) a₂ g
  obtain ⟨b₂, q₂⟩ := b₁.comp (by omega) a₃ g
  have ev : gpull (gpull (gpull g φ₁) φ₂) (fun z => P.mulVec z) =ᶠ[𝓝 0] gpull g fun z => φ₁ (φ₂ (P.mulVec z)) := by
    filter_upwards [a₃.1.mem_nhds z₃] with z hz
    have h := q₁ _ (a₃.2.1 hz)
    rw [← q₂ z hz]
    show (jac (fun z => P.mulVec z) z).transpose * gpull (gpull g φ₁) φ₂ (P.mulVec z) * jac (fun z => P.mulVec z) z = _
    rw [h]; rfl
  have m₄ : gpull (gpull (gpull g φ₁) φ₂) (fun z => P.mulVec z) 0 = Matrix.diagonal sg := by
    rw [m₃, m₂, G₁]
    calc _ = (P⁻¹ * P).transpose * Matrix.diagonal sg * (P⁻¹ * P) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hPP]; simp
  have evd := ev.mono fun z hz => congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.det
    - (gpull (gpull (gpull g φ₁) φ₂) (fun z => P.mulVec z) 0).det) hz
  have evK : ∀ α, conG (gpull (gpull (gpull g φ₁) φ₂) fun z => P.mulVec z) α =ᶠ[𝓝 0] conG (gpull g fun z => φ₁ (φ₂ (P.mulVec z))) α := fun α => by
    filter_upwards [ev.eventually_nhds] with z hz using (third_congr hz).2.2.2.2.1 α
  refine ⟨V₃, fun z => φ₁ (φ₂ (P.mulVec z)), 0, b₂.1, z₃, by beta_reduce; rw [Matrix.mulVec_zero, e₂, e₁], b₂.2.1, b₂.2.2.1, b₂.2.2.2.1,
    b₂.2.2.2.2, by rw [← ev.self_of_nhds]; exact m₄, fun μ ν l => ?_, ?_, fun α => flat_iff_pdl.1 ((K₃ α).congr (evK α))⟩
  · rw [← (third_congr ev).1]; exact k₃ μ ν l
  · exact (flat_sub_iff (by rw [ev.self_of_nhds])).1 (D₃.congr evd)

/-- Both directions for a field with the two properties. -/
theorem chartIff_of_field {n : ℕ} (hn : 2 ≤ n) {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : Sig B) {V : Fin 4 → MvPolynomial (Fin 4) ℝ}
    (hV : Residual B V) (ha : ∀ m : Fin 4 →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → (pairing B V V).coeff m = 0) (hb : PairingOnto B n V) :
    ChartIff (n + 2) := fun U g hU hC hs hd x hx hL =>
  ⟨fun h => (coordThirdFlat U g hU (fun μ ν => (hC μ ν).of_le (by exact_mod_cast (by omega : 3 ≤ n + 2))) hs hd x hx hL).1
      (chart_three.1 (h.third (by omega))),
    fun h => chart_of_field hn hB hV ha hb ⟨hU, hC, hs, hd⟩ hx hL h.1 h.2⟩

/-- `ChartStage`. -/
theorem chartStage : ChartStage := fun _ _ _ hn hB hV ha hb => chartIff_of_field hn hB hV ha hb

theorem Sig.isSymm {B : Matrix (Fin 4) (Fin 4) ℝ} (h : Sig B) : B.IsSymm := by
  obtain ⟨c, P, -, -, rfl⟩ := h
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- `ChartStageApprox`. -/
theorem chartStageApprox : ChartStageApprox := by
  intro n B hn hB Y _ _ _ π hπ V₀ S r ε K R hV hS ε0 K0 R0 hr hε hK h1 h2
  obtain ⟨V, v1, v2, v3⟩ := exists_exact hB.isSymm π hπ V₀ S hV hS ε0 K0 R0 hr hε hK h1 h2
  exact chartIff_of_field hn hB v1 v2 v3

/-- `ChartStageFour`: `chartStage` for the field `V4` of four plane waves. -/
theorem chartStageFour : ChartStageFour :=
  chartIff_of_field (n := 2) le_rfl ⟨1, 1, one_ne_zero, by simp, by simp⟩ V4_residual (fun m _ _ => by rw [V4_pairing]; simp) V4_onto

end Einstein1915.Nov25
