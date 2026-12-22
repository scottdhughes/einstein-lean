import EinsteinFormal.Nov1915.Proofs20
import EinsteinFormal.Nov1915.Statements20b

/-!
# Proofs: planarity, uniqueness and global continuation of orbits (18 November 1915), leg 20b

Proves `EinsteinFormal.Nov1915.Statements20b`: `planarMotion`, `halfOrbitUnique`, and `globalOrbitExists`.
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4 Set Filter Topology

/-! ## 1. Planarity of central-force motion -/

private lemma cross_const {x v : ℝ → Pt} {f : ℝ → ℝ} (hm : Moves x v)
    (ha : ∀ s (ν : Fin 4), ν ≠ 3 → HasDerivAt (fun s => v s ν) (f s * x s ν) s)
    (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) :
    ∀ s : ℝ, x s i * v s j - x s j * v s i = x 0 i * v 0 j - x 0 j * v 0 i := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t => x t i * v t j - x t j * v t i) 0 s := by
    intro s
    have h1 := (hm s i).mul (ha s j hj)
    have h2 := (hm s j).mul (ha s i hi)
    have h3 := h1.sub h2
    have h0 : v s i * v s j + x s i * (f s * x s j) - (v s j * v s i + x s j * (f s * x s i)) = 0 := by ring
    rwa [h0] at h3
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
  intro s
  exact hconst s 0

private lemma rotMatrix_of_unit (n₀ n₁ n₂ : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 = 1) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      R.transpose * R = 1 ∧ R * R.transpose = 1 ∧ R.det = 1
      ∧ R 2 0 = n₀ ∧ R 2 1 = n₁ ∧ R 2 2 = n₂ := by
  by_cases h01 : n₀ ^ 2 + n₁ ^ 2 = 0
  · have hn0 : n₀ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁]
    have hn1 : n₁ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁]
    have hn2sq : n₂ ^ 2 = 1 := by nlinarith
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, n₂, 0], ![0, 0, n₂]]
    refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [R, Matrix.mul_apply, Fin.sum_univ_three]; try nlinarith [hn2sq])
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [R, Matrix.mul_apply, Fin.sum_univ_three]; try nlinarith [hn2sq])
    · simp [R, Matrix.det_fin_three]; nlinarith [hn2sq]
    · simp [R, hn0]
    · simp [R, hn1]
    · simp [R]
  · have hspos : 0 < n₀ ^ 2 + n₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
    set s := Real.sqrt (n₀ ^ 2 + n₁ ^ 2) with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hspos
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs_sq : s ^ 2 = n₀ ^ 2 + n₁ ^ 2 := Real.sq_sqrt hspos.le
    let R : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![
        ![-n₁ / s, n₀ / s, 0],
        ![-n₀ * n₂ / s, -n₁ * n₂ / s, s],
        ![n₀, n₁, n₂]]
    have hsn : n₂ ^ 2 = 1 - s ^ 2 := by linarith
    have hs4 : s ^ 4 = (n₀ ^ 2 + n₁ ^ 2) ^ 2 := by rw [← hs_sq]; ring
    refine ⟨R, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · ext i j
      fin_cases i <;> fin_cases j
      all_goals
        simp [R, Matrix.mul_apply, Fin.sum_univ_three]
        try field_simp [hs_ne]
        try simp only [hsn]
        try simp only [hs_sq]
        ring
    · ext i j
      fin_cases i <;> fin_cases j
      all_goals
        simp [R, Matrix.mul_apply, Fin.sum_univ_three]
        try field_simp [hs_ne]
        try simp only [hsn]
        try simp only [hs_sq, hs4]
        ring
    · simp [R, Matrix.det_fin_three]
      field_simp [hs_ne]
      nlinarith [hs_sq, hn]

private lemma rot_cross_row2 (R : Matrix (Fin 3) (Fin 3) ℝ) (hRRt : R * R.transpose = 1) (hdet : R.det = 1)
    (a b : Fin 3 → ℝ) :
    (∑ j : Fin 3, R 0 j * a j) * (∑ j : Fin 3, R 1 j * b j)
      - (∑ j : Fin 3, R 1 j * a j) * (∑ j : Fin 3, R 0 j * b j)
      = R 2 0 * (a 1 * b 2 - a 2 * b 1)
        + R 2 1 * (a 2 * b 0 - a 0 * b 2)
        + R 2 2 * (a 0 * b 1 - a 1 * b 0) := by
  have h00 : R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2 = 1 := by
    have := congr_fun (congr_fun hRRt 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
  have h11 : R 1 0 ^ 2 + R 1 1 ^ 2 + R 1 2 ^ 2 = 1 := by
    have := congr_fun (congr_fun hRRt 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
  have h22 : R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 := by
    have := congr_fun (congr_fun hRRt 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
  have h01 : R 0 0 * R 1 0 + R 0 1 * R 1 1 + R 0 2 * R 1 2 = 0 := by
    have := congr_fun (congr_fun hRRt 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
  have hdet' :
      (R 0 1 * R 1 2 - R 0 2 * R 1 1) * R 2 0
      + (R 0 2 * R 1 0 - R 0 0 * R 1 2) * R 2 1
      + (R 0 0 * R 1 1 - R 0 1 * R 1 0) * R 2 2 = 1 := by
    rw [Matrix.det_fin_three] at hdet
    linarith
  have hsq_eq : ∀ c0 c1 c2 : ℝ,
      c0 = R 0 1 * R 1 2 - R 0 2 * R 1 1 →
      c1 = R 0 2 * R 1 0 - R 0 0 * R 1 2 →
      c2 = R 0 0 * R 1 1 - R 0 1 * R 1 0 →
      c0 = R 2 0 ∧ c1 = R 2 1 ∧ c2 = R 2 2 := by
    intro c0 c1 c2 e0 e1 e2
    have hcsq : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 = 1 := by
      have hlag : c0 ^ 2 + c1 ^ 2 + c2 ^ 2
          = (R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2) * (R 1 0 ^ 2 + R 1 1 ^ 2 + R 1 2 ^ 2)
            - (R 0 0 * R 1 0 + R 0 1 * R 1 1 + R 0 2 * R 1 2) ^ 2 := by
        rw [e0, e1, e2]; ring
      rw [hlag, h00, h11, h01]; ring
    have hcdot : c0 * R 2 0 + c1 * R 2 1 + c2 * R 2 2 = 1 := by
      rw [e0, e1, e2]; exact hdet'
    have hdiff : (c0 - R 2 0) ^ 2 + (c1 - R 2 1) ^ 2 + (c2 - R 2 2) ^ 2 = 0 := by
      have hexp : (c0 - R 2 0) ^ 2 + (c1 - R 2 1) ^ 2 + (c2 - R 2 2) ^ 2
          = (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) + (R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2)
            - 2 * (c0 * R 2 0 + c1 * R 2 1 + c2 * R 2 2) := by ring
      rw [hexp, hcsq, h22, hcdot]; ring
    have h0 : (c0 - R 2 0) ^ 2 = 0 := by
      linarith [sq_nonneg (c0 - R 2 0), sq_nonneg (c1 - R 2 1), sq_nonneg (c2 - R 2 2)]
    have h1 : (c1 - R 2 1) ^ 2 = 0 := by
      linarith [sq_nonneg (c0 - R 2 0), sq_nonneg (c1 - R 2 1), sq_nonneg (c2 - R 2 2)]
    have h2 : (c2 - R 2 2) ^ 2 = 0 := by
      linarith [sq_nonneg (c0 - R 2 0), sq_nonneg (c1 - R 2 1), sq_nonneg (c2 - R 2 2)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h0),
           sub_eq_zero.mp (sq_eq_zero_iff.mp h1),
           sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  obtain ⟨hc0, hc1, hc2⟩ := hsq_eq _ _ _ rfl rfl rfl
  simp only [Fin.sum_univ_three]
  rw [← hc0, ← hc1, ← hc2]
  ring

theorem planarMotion : PlanarMotion := by
  intro x v f hm ha
  refine ⟨x 0 1 * v 0 2 - x 0 2 * v 0 1,
          x 0 2 * v 0 0 - x 0 0 * v 0 2,
          x 0 0 * v 0 1 - x 0 1 * v 0 0, ?_, ?_, ?_⟩
  · intro s
    exact ⟨cross_const hm ha 1 2 (by decide) (by decide) s,
           cross_const hm ha 2 0 (by decide) (by decide) s,
           cross_const hm ha 0 1 (by decide) (by decide) s⟩
  · intro s
    have h0 := cross_const hm ha 1 2 (by decide) (by decide) s
    have h1 := cross_const hm ha 2 0 (by decide) (by decide) s
    have h2 := cross_const hm ha 0 1 (by decide) (by decide) s
    constructor
    · rw [← h0, ← h1, ← h2]; ring
    · rw [← h0, ← h1, ← h2]; ring
  · intro hLne
    set L₀ := x 0 1 * v 0 2 - x 0 2 * v 0 1
    set L₁ := x 0 2 * v 0 0 - x 0 0 * v 0 2
    set L₂ := x 0 0 * v 0 1 - x 0 1 * v 0 0
    have hLpos : 0 < L₀ ^ 2 + L₁ ^ 2 + L₂ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hLne)
    set nrm := Real.sqrt (L₀ ^ 2 + L₁ ^ 2 + L₂ ^ 2)
    have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hLpos
    have hnrm_ne : nrm ≠ 0 := hnrm_pos.ne'
    have hnrm_sq : nrm ^ 2 = L₀ ^ 2 + L₁ ^ 2 + L₂ ^ 2 := Real.sq_sqrt hLpos.le
    have hunit : (L₀ / nrm) ^ 2 + (L₁ / nrm) ^ 2 + (L₂ / nrm) ^ 2 = 1 := by
      field_simp [hnrm_ne]; linarith
    obtain ⟨R, hR, hRRt, hdet, hR0, hR1, hR2⟩ :=
      rotMatrix_of_unit (L₀ / nrm) (L₁ / nrm) (L₂ / nrm) hunit
    refine ⟨R, hR, hdet, fun s => ?_⟩
    have hc0 : x s 1 * v s 2 - x s 2 * v s 1 = L₀ := cross_const hm ha 1 2 (by decide) (by decide) s
    have hc1 : x s 2 * v s 0 - x s 0 * v s 2 = L₁ := cross_const hm ha 2 0 (by decide) (by decide) s
    have hc2 : x s 0 * v s 1 - x s 1 * v s 0 = L₂ := cross_const hm ha 0 1 (by decide) (by decide) s
    have hperp_x : L₀ * x s 0 + L₁ * x s 1 + L₂ * x s 2 = 0 := by rw [← hc0, ← hc1, ← hc2]; ring
    have hperp_v : L₀ * v s 0 + L₁ * v s 1 + L₂ * v s 2 = 0 := by rw [← hc0, ← hc1, ← hc2]; ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_three, hR0, hR1, hR2, Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue]
      have : L₀ / nrm * x s 0 + L₁ / nrm * x s 1 + L₂ / nrm * x s 2
          = (L₀ * x s 0 + L₁ * x s 1 + L₂ * x s 2) / nrm := by ring
      change L₀ / nrm * x s 0 + L₁ / nrm * x s 1 + L₂ / nrm * x s 2 = 0
      rw [this, hperp_x, zero_div]
    · simp only [Fin.sum_univ_three, hR0, hR1, hR2, Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue]
      have : L₀ / nrm * v s 0 + L₁ / nrm * v s 1 + L₂ / nrm * v s 2
          = (L₀ * v s 0 + L₁ * v s 1 + L₂ * v s 2) / nrm := by ring
      change L₀ / nrm * v s 0 + L₁ / nrm * v s 1 + L₂ / nrm * v s 2 = 0
      rw [this, hperp_v, zero_div]
    · have hcr := rot_cross_row2 R hRRt hdet (fun j => x s j.castSucc) (fun j => v s j.castSucc)
      rw [hcr, hR0, hR1, hR2]
      change L₀ / nrm * (x s 1 * v s 2 - x s 2 * v s 1)
        + L₁ / nrm * (x s 2 * v s 0 - x s 0 * v s 2)
        + L₂ / nrm * (x s 0 * v s 1 - x s 1 * v s 0) = nrm
      rw [hc0, hc1, hc2]
      field_simp [hnrm_ne]
      linarith

/-! ## 2. Uniqueness of the half-orbit of (11) -/

private lemma deriv_nonneg_of_strictMonoOn {X : ℝ → ℝ} {a b φ d : ℝ}
    (hmono : StrictMonoOn X (Icc a b)) (hφ : φ ∈ Ioo a b) (hd : HasDerivAt X d φ) : 0 ≤ d := by
  by_contra hneg
  push Not at hneg
  have hlim := hd.tendsto_slope_zero_right
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (X (φ + t) - X φ) < 0 :=
    hlim.eventually (Iio_mem_nhds hneg)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (b - φ) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hφ.2)
  obtain ⟨t, ht_neg, ht_pos, ht_lt⟩ := (hev1.and hev2).exists
  have hmem1 : φ ∈ Icc a b := Ioo_subset_Icc_self hφ
  have hmem2 : φ + t ∈ Icc a b := ⟨by linarith [hφ.1], by linarith⟩
  have hXlt : X φ < X (φ + t) := hmono hmem1 hmem2 (by linarith)
  have hslope_pos : 0 < t⁻¹ • (X (φ + t) - X φ) := by
    rw [smul_eq_mul]
    exact mul_pos (inv_pos.mpr ht_pos) (sub_pos.mpr hXlt)
  linarith

private lemma Adm.ang_comp_eq {A B α α₁ α₂ φ₁ φ₂ : ℝ} {X X' : ℝ → ℝ} (h : Adm A B α α₁ α₂)
    (hlt : φ₁ < φ₂)
    (hd : ∀ φ ∈ Icc φ₁ φ₂, HasDerivAt X (X' φ) φ)
    (hsq : ∀ φ ∈ Icc φ₁ φ₂, X' φ ^ 2 = P11 A B α (X φ))
    (hmono : StrictMonoOn X (Icc φ₁ φ₂))
    (hX1 : X φ₁ = α₁) (hX2 : X φ₂ = α₂) :
    ∀ φ ∈ Icc φ₁ φ₂, ang A B α α₁ (X φ) = φ - φ₁ := by
  have hXcont : ContinuousOn X (Icc φ₁ φ₂) := fun φ hφ => (hd φ hφ).continuousAt.continuousWithinAt
  have hXmaps : MapsTo X (Icc φ₁ φ₂) (Icc α₁ α₂) := fun φ hφ => by
    refine ⟨?_, ?_⟩
    · rw [← hX1]; exact hmono.monotoneOn (left_mem_Icc.mpr hlt.le) hφ hφ.1
    · rw [← hX2]; exact hmono.monotoneOn hφ (right_mem_Icc.mpr hlt.le) hφ.2
  set F : ℝ → ℝ := fun φ => ang A B α α₁ (X φ) - (φ - φ₁)
  have hFcont : ContinuousOn F (Icc φ₁ φ₂) :=
    (h.ang_continuousOn.comp hXcont hXmaps).sub (continuousOn_id.sub continuousOn_const)
  have hFderiv : ∀ φ ∈ Ioo φ₁ φ₂, HasDerivAt F 0 φ := by
    intro φ hφ
    have hφIcc : φ ∈ Icc φ₁ φ₂ := Ioo_subset_Icc_self hφ
    have hXlo : α₁ < X φ := by rw [← hX1]; exact hmono (left_mem_Icc.mpr hlt.le) hφIcc hφ.1
    have hXhi : X φ < α₂ := by rw [← hX2]; exact hmono hφIcc (right_mem_Icc.mpr hlt.le) hφ.2
    have hPpos : 0 < P11 A B α (X φ) := h.pos hXlo hXhi
    have hX'_nonneg : 0 ≤ X' φ := deriv_nonneg_of_strictMonoOn hmono hφ (hd φ hφIcc)
    have hX'_eq : X' φ = Real.sqrt (P11 A B α (X φ)) := by
      rw [← hsq φ hφIcc, Real.sqrt_sq hX'_nonneg]
    have hcomp : HasDerivAt (fun ψ => ang A B α α₁ (X ψ)) (g11 A B α (X φ) * X' φ) φ :=
      (h.ang_hasDerivAt hXlo hXhi).comp φ (hd φ hφIcc)
    have hprod : g11 A B α (X φ) * X' φ = 1 := by
      rw [hX'_eq, g11]
      have hsne : Real.sqrt (P11 A B α (X φ)) ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
      field_simp [hsne]
    rw [hprod] at hcomp
    have hsub : HasDerivAt (fun ψ => ang A B α α₁ (X ψ) - (ψ - φ₁)) (1 - 1) φ :=
      hcomp.sub ((hasDerivAt_id φ).sub_const φ₁)
    simpa [F] using hsub
  intro φ hφ
  rcases eq_or_lt_of_le hφ.1 with rfl | hφgt
  · rw [hX1, ang_left, sub_self]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hφgt
      (hFcont.mono (Icc_subset_Icc_right hφ.2))
      (fun ψ hψ => hFderiv ψ ⟨hψ.1, lt_of_lt_of_le hψ.2 hφ.2⟩)
    have hdiff0 : F φ - F φ₁ = 0 := by
      have hne : φ - φ₁ ≠ 0 := sub_ne_zero.mpr hφgt.ne'
      have := hslope.symm
      rw [div_eq_zero_iff] at this
      exact this.resolve_right hne
    have hF1 : F φ₁ = 0 := by simp [F, hX1, ang_left]
    have hFφ : F φ = 0 := by linarith
    dsimp only [F] at hFφ
    linarith

theorem halfOrbitUnique : HalfOrbitUnique := by
  intro A B α α₁ α₂ φ₁ φ₂ ψ₂ X X' Y Y' hα h1 h12 r1 r2 hu hltX hltY
    hdX hsqX hmonoX hX1 hX2 hdY hsqY hmonoY hY1 hY2
  have h : Adm A B α α₁ α₂ := ⟨hα, h1, h12, r1, r2, hu⟩
  have hAX := h.ang_comp_eq hltX hdX hsqX hmonoX hX1 hX2
  have hAY := h.ang_comp_eq hltY hdY hsqY hmonoY hY1 hY2
  have hspanX : ang A B α α₁ α₂ = φ₂ - φ₁ := by
    have := hAX φ₂ (right_mem_Icc.mpr hltX.le); rwa [hX2] at this
  have hspanY : ang A B α α₁ α₂ = ψ₂ - φ₁ := by
    have := hAY ψ₂ (right_mem_Icc.mpr hltY.le); rwa [hY2] at this
  have hψ : ψ₂ = φ₂ := by linarith
  refine ⟨hψ, fun φ hφ => ?_⟩
  have hφY : φ ∈ Icc φ₁ ψ₂ := hψ ▸ hφ
  have hXmem : X φ ∈ Icc α₁ α₂ := ⟨hX1 ▸ hmonoX.monotoneOn (left_mem_Icc.mpr hltX.le) hφ hφ.1,
    hX2 ▸ hmonoX.monotoneOn hφ (right_mem_Icc.mpr hltX.le) hφ.2⟩
  have hYmem : Y φ ∈ Icc α₁ α₂ := ⟨hY1 ▸ hmonoY.monotoneOn (left_mem_Icc.mpr hltY.le) hφY hφY.1,
    hY2 ▸ hmonoY.monotoneOn hφY (right_mem_Icc.mpr hltY.le) hφY.2⟩
  exact h.ang_strictMono.injOn hYmem hXmem (by rw [hAY φ hφY, hAX φ hφ])

/-! ## 3. Global multi-revolution periodic continuation -/

/-- Centered reduction modulo `2L` into `[-L, L)`. -/
private noncomputable def modCenter (L φ : ℝ) : ℝ :=
  φ - 2 * L * (⌊(φ + L) / (2 * L)⌋ : ℝ)

private noncomputable def Xglob (A B α α₁ α₂ : ℝ) (φ : ℝ) : ℝ :=
  Xe A B α α₁ α₂ (modCenter (ang A B α α₁ α₂) φ)

private noncomputable def Xglob' (A B α α₁ α₂ : ℝ) (φ : ℝ) : ℝ :=
  Xe' A B α α₁ α₂ (modCenter (ang A B α α₁ α₂) φ)

private lemma modCenter_add_period {L : ℝ} (hL : 0 < L) (φ : ℝ) :
    modCenter L (φ + 2 * L) = modCenter L φ := by
  unfold modCenter
  have h2L : 2 * L ≠ 0 := by linarith
  have hdiv : (φ + 2 * L + L) / (2 * L) = (φ + L) / (2 * L) + 1 := by
    field_simp [h2L]; ring
  rw [hdiv, Int.floor_add_one]
  push_cast
  ring

private lemma modCenter_eq_sub {L : ℝ} (hL : 0 < L) {n : ℤ} {φ : ℝ}
    (hlo : (2 * (n : ℝ) - 1) * L ≤ φ) (hhi : φ < (2 * (n : ℝ) + 1) * L) :
    modCenter L φ = φ - 2 * (n : ℝ) * L := by
  unfold modCenter
  have h2L : 0 < 2 * L := by linarith
  have hfloor : ⌊(φ + L) / (2 * L)⌋ = n := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ h2L]; linarith
    · rw [div_lt_iff₀ h2L]; linarith
  rw [hfloor]; ring

private lemma Adm.Xglob_eq_Xe_on_Icc {A B α α₁ α₂ : ℝ} (h : Adm A B α α₁ α₂) (n : ℤ) {φ : ℝ}
    (hlo : (2 * (n : ℝ) - 1) * ang A B α α₁ α₂ ≤ φ)
    (hhi : φ ≤ (2 * (n : ℝ) + 1) * ang A B α α₁ α₂) :
    Xglob A B α α₁ α₂ φ = Xe A B α α₁ α₂ (φ - 2 * (n : ℝ) * ang A B α α₁ α₂) := by
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · simp only [Xglob, modCenter_eq_sub h.ang_pos hlo hlt]
  · have hmod : modCenter (ang A B α α₁ α₂) ((2 * (n : ℝ) + 1) * ang A B α α₁ α₂)
        = -ang A B α α₁ α₂ := by
      have hlo' : (2 * ((n + 1 : ℤ) : ℝ) - 1) * ang A B α α₁ α₂
          ≤ (2 * (n : ℝ) + 1) * ang A B α α₁ α₂ := by push_cast; linarith
      have hhi' : (2 * (n : ℝ) + 1) * ang A B α α₁ α₂
          < (2 * ((n + 1 : ℤ) : ℝ) + 1) * ang A B α α₁ α₂ := by
        push_cast; linarith [h.ang_pos]
      rw [modCenter_eq_sub h.ang_pos hlo' hhi']
      push_cast; ring
    have hsub : (2 * (n : ℝ) + 1) * ang A B α α₁ α₂ - 2 * (n : ℝ) * ang A B α α₁ α₂
        = ang A B α α₁ α₂ := by ring
    unfold Xglob
    rw [hmod, hsub, h.Xe_bot, h.Xe_top]

set_option maxHeartbeats 1000000 in
private lemma Adm.Xglob_hasDerivAt {A B α α₁ α₂ : ℝ} (h : Adm A B α α₁ α₂) (φ : ℝ) :
    HasDerivAt (Xglob A B α α₁ α₂) (Xglob' A B α α₁ α₂ φ) φ := by
  have hL : 0 < ang A B α α₁ α₂ := h.ang_pos
  set n : ℤ := ⌊(φ + ang A B α α₁ α₂) / (2 * ang A B α α₁ α₂)⌋
  have h2L : 0 < 2 * ang A B α α₁ α₂ := by linarith
  have hfloor_lo : (2 * (n : ℝ) - 1) * ang A B α α₁ α₂ ≤ φ := by
    have := Int.floor_le ((φ + ang A B α α₁ α₂) / (2 * ang A B α α₁ α₂))
    rw [le_div_iff₀ h2L] at this; linarith
  have hfloor_hi : φ < (2 * (n : ℝ) + 1) * ang A B α α₁ α₂ := by
    have := Int.lt_floor_add_one ((φ + ang A B α α₁ α₂) / (2 * ang A B α α₁ α₂))
    rw [div_lt_iff₀ h2L] at this; linarith
  rcases lt_or_eq_of_le hfloor_lo with hgt | heq
  · have hmod_φ : modCenter (ang A B α α₁ α₂) φ = φ - 2 * (n : ℝ) * ang A B α α₁ α₂ :=
      modCenter_eq_sub hL hfloor_lo hfloor_hi
    have hev : Xglob A B α α₁ α₂ =ᶠ[𝓝 φ]
        fun ψ => Xe A B α α₁ α₂ (ψ - 2 * (n : ℝ) * ang A B α α₁ α₂) := by
      filter_upwards [Ioo_mem_nhds hgt hfloor_hi] with ψ hψ
      exact h.Xglob_eq_Xe_on_Icc n hψ.1.le hψ.2.le
    have hshift : HasDerivAt (fun ψ : ℝ => ψ - 2 * (n : ℝ) * ang A B α α₁ α₂) 1 φ :=
      (hasDerivAt_id φ).sub_const _
    have hd : HasDerivAt (fun ψ => Xe A B α α₁ α₂ (ψ - 2 * (n : ℝ) * ang A B α α₁ α₂))
        (Xe' A B α α₁ α₂ (φ - 2 * (n : ℝ) * ang A B α α₁ α₂)) φ := by
      have hc := (h.Xe_hasDerivAt (φ - 2 * (n : ℝ) * ang A B α α₁ α₂)).comp φ hshift
      rw [mul_one] at hc
      exact hc
    rw [Xglob', hmod_φ]
    exact hd.congr_of_eventuallyEq hev
  · have hmod_φ : modCenter (ang A B α α₁ α₂) φ = -ang A B α α₁ α₂ := by
      rw [modCenter_eq_sub hL hfloor_lo hfloor_hi, ← heq]; ring
    have hderiv0 : Xglob' A B α α₁ α₂ φ = 0 := by
      unfold Xglob'
      rw [hmod_φ, Xe', h.Xe_bot, h.r2, Real.sqrt_zero, mul_zero]
    rw [hderiv0]
    have hleft_sub : φ - 2 * ((n - 1 : ℤ) : ℝ) * ang A B α α₁ α₂ = ang A B α α₁ α₂ := by
      rw [← heq]; push_cast; ring
    have hright_sub : φ - 2 * (n : ℝ) * ang A B α α₁ α₂ = -ang A B α α₁ α₂ := by
      rw [← heq]; ring
    have hd_left_full : HasDerivAt
        (fun ψ => Xe A B α α₁ α₂ (ψ - 2 * ((n - 1 : ℤ) : ℝ) * ang A B α α₁ α₂)) 0 φ := by
      have hshift : HasDerivAt (fun ψ : ℝ => ψ - 2 * ((n - 1 : ℤ) : ℝ) * ang A B α α₁ α₂) 1 φ :=
        (hasDerivAt_id φ).sub_const _
      have hXeL : HasDerivAt (Xe A B α α₁ α₂) 0 (φ - 2 * ((n - 1 : ℤ) : ℝ) * ang A B α α₁ α₂) := by
        rw [hleft_sub]
        have hXe'L : Xe' A B α α₁ α₂ (ang A B α α₁ α₂) = 0 := by
          rw [Xe', h.Xe_top, h.r2, Real.sqrt_zero, mul_zero]
        simpa [hXe'L] using h.Xe_hasDerivAt (ang A B α α₁ α₂)
      have hc := hXeL.comp φ hshift
      rw [zero_mul] at hc
      exact hc
    have hd_right_full : HasDerivAt
        (fun ψ => Xe A B α α₁ α₂ (ψ - 2 * (n : ℝ) * ang A B α α₁ α₂)) 0 φ := by
      have hshift : HasDerivAt (fun ψ : ℝ => ψ - 2 * (n : ℝ) * ang A B α α₁ α₂) 1 φ :=
        (hasDerivAt_id φ).sub_const _
      have hXemL : HasDerivAt (Xe A B α α₁ α₂) 0 (φ - 2 * (n : ℝ) * ang A B α α₁ α₂) := by
        rw [hright_sub]
        have hXe'mL : Xe' A B α α₁ α₂ (-ang A B α α₁ α₂) = 0 := by
          rw [Xe', h.Xe_bot, h.r2, Real.sqrt_zero, mul_zero]
        simpa [hXe'mL] using h.Xe_hasDerivAt (-ang A B α α₁ α₂)
      have hc := hXemL.comp φ hshift
      rw [zero_mul] at hc
      exact hc
    have hleft_within : HasDerivWithinAt (Xglob A B α α₁ α₂) 0 (Iic φ) φ := by
      refine hd_left_full.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_Iic.mpr le_rfl)
      have hmem : Icc (φ - 2 * ang A B α α₁ α₂) φ ∈ 𝓝[Iic φ] φ :=
        mem_nhdsWithin.mpr ⟨Ioi (φ - 2 * ang A B α α₁ α₂), isOpen_Ioi, mem_Ioi.mpr (by linarith),
          fun ψ hψ => ⟨(mem_Ioi.mp hψ.1).le, mem_Iic.mp hψ.2⟩⟩
      filter_upwards [hmem] with ψ hψ
      exact h.Xglob_eq_Xe_on_Icc (n - 1) (by push_cast; linarith [hψ.1]) (by push_cast; linarith [hψ.2])
    have hright_within : HasDerivWithinAt (Xglob A B α α₁ α₂) 0 (Ici φ) φ := by
      refine hd_right_full.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
      have hmem : Icc φ (φ + 2 * ang A B α α₁ α₂) ∈ 𝓝[Ici φ] φ :=
        mem_nhdsWithin.mpr ⟨Iio (φ + 2 * ang A B α α₁ α₂), isOpen_Iio, mem_Iio.mpr (by linarith),
          fun ψ hψ => ⟨mem_Ici.mp hψ.2, (mem_Iio.mp hψ.1).le⟩⟩
      filter_upwards [hmem] with ψ hψ
      exact h.Xglob_eq_Xe_on_Icc n (by linarith [hψ.1]) (by linarith [hψ.2])
    have hunion := hleft_within.union hright_within
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

theorem globalOrbitExists : GlobalOrbitExists := by
  intro A B α a e hα ha he0 he1 r1 r2 hk
  have h1e : 0 < 1 - e := by linarith
  have h1e' : 0 < 1 + e := by linarith
  set α₁ := 1 / (a * (1 + e))
  set α₂ := 1 / (a * (1 - e))
  have h : Adm A B α α₁ α₂ := by
    refine ⟨hα, by positivity, ?_, r1, r2, ?_⟩
    · exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    · have hsum : α₁ + α₂ = 2 * (1 / (a * (1 - e ^ 2))) := by
        have : 1 - e ^ 2 = (1 - e) * (1 + e) := by ring
        dsimp [α₁, α₂]; rw [this]; field_simp; ring
      rw [hsum]
      have : α * (2 * (1 / (a * (1 - e ^ 2)))) = 2 * (α / (a * (1 - e ^ 2))) := by ring
      rw [this]; linarith
  refine ⟨ang A B α α₁ α₂, Xglob A B α α₁ α₂, Xglob' A B α α₁ α₂, h.ang_pos,
    fun φ => h.Xglob_hasDerivAt φ,
    fun φ => h.Xe'_sq (modCenter (ang A B α α₁ α₂) φ),
    fun φ => by simp only [Xglob, modCenter_add_period h.ang_pos φ], ?_, ?_, ?_⟩
  · intro n
    constructor
    · rw [h.Xglob_eq_Xe_on_Icc n (by linarith [h.ang_pos]) (by linarith [h.ang_pos])]
      have : 2 * (n : ℝ) * ang A B α α₁ α₂ - 2 * (n : ℝ) * ang A B α α₁ α₂ = 0 := by ring
      rw [this]; exact h.Xe_zero
    · rw [h.Xglob_eq_Xe_on_Icc n (by linarith [h.ang_pos]) le_rfl]
      have : (2 * (n : ℝ) + 1) * ang A B α α₁ α₂ - 2 * (n : ℝ) * ang A B α α₁ α₂
          = ang A B α α₁ α₂ := by ring
      rw [this]; exact h.Xe_top
  · intro n
    constructor
    · intro x hx y hy hxy
      rw [h.Xglob_eq_Xe_on_Icc n (by linarith [hx.1, h.ang_pos]) hx.2,
          h.Xglob_eq_Xe_on_Icc n (by linarith [hy.1, h.ang_pos]) hy.2]
      exact h.Xe_strictMono ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
    · intro x hx y hy hxy
      rw [h.Xglob_eq_Xe_on_Icc n hx.1 (by linarith [hx.2, h.ang_pos]),
          h.Xglob_eq_Xe_on_Icc n hy.1 (by linarith [hy.2, h.ang_pos])]
      exact h.Xe_strictAnti ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  · intro n
    set L := ang A B α α₁ α₂
    have hbounds := eq13 A B α a e (-L) 0 L (Xe A B α α₁ α₂) (Xe' A B α α₁ α₂)
      hα ha he0 he1 r1 r2 hk (by linarith [h.ang_pos]) h.ang_pos
      (fun φ _ => h.Xe_hasDerivAt φ) (fun φ _ => h.Xe'_sq φ)
      h.Xe_strictAnti h.Xe_strictMono h.Xe_bot h.Xe_zero h.Xe_top
    have h2L : L - -L = 2 * L := by ring
    rw [h2L] at hbounds
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact ⟨mul_le_mul_of_nonneg_left hbounds.1 hn, mul_le_mul_of_nonneg_left hbounds.2 hn⟩

end Einstein1915.Nov18
