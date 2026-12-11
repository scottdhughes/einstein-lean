import EinsteinFormal.Penrose1965.Statements70
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Proofs for Raychaudhuri (1955) focusing comparison and trapped round spheres (setting of Penrose 1965), leg 70

Proves all three statements of `EinsteinFormal.Penrose1965.Statements70`:
* `eqRaychaudhuriDecomposition`
* `eqConjugatePointFocusing`
* `eqPenroseTrappedFocusing`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1965.Penrose

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gEF efLineElem)
open Einstein1939.OppenheimerSnyder (osScale osMass osSurfaceRadius osHorizonAngle)

/-! ## 1. Raychaudhuri–Sachs algebraic decomposition -/

private lemma frobNormSq_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobNormSq M := by
  unfold frobNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobNormSq_eq_zero_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    unfold frobNormSq at h
    have hrow : ∀ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h i
        (Finset.mem_univ i)
    ext i j
    have hij : (M i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (M i k))).mp (hrow i) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp [frobNormSq]

theorem eqRaychaudhuriDecomposition : EqRaychaudhuriDecomposition := by
  intro d hd B
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hdecomp : B = (expansionScalar B / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      shearTensor B + vorticityTensor B := by
    ext i j
    simp only [expansionScalar, shearTensor, vorticityTensor, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  have hσ_sym : (shearTensor B)ᵀ = shearTensor B := by
    ext i j
    simp only [shearTensor, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm]
    ring
  have hσ_tr : (shearTensor B).trace = 0 := by
    unfold shearTensor
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    field_simp [hd_ne]
    ring
  have hω_anti : (vorticityTensor B)ᵀ = -vorticityTensor B := by
    ext i j
    simp only [vorticityTensor, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hω_tr : (vorticityTensor B).trace = 0 := by
    unfold vorticityTensor
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_transpose]
    simp
  have htrB2 : (B * B).trace =
      expansionScalar B ^ 2 / (d : ℝ) + frobNormSq (shearTensor B) - frobNormSq (vorticityTensor B) := by
    set θ := expansionScalar B
    set σ := shearTensor B
    set ω := vorticityTensor B
    have hσ_ij : ∀ i j : Fin d, σ j i = σ i j := fun i j => by
      have := congr_fun (congr_fun hσ_sym i) j
      simpa [Matrix.transpose_apply] using this
    have hω_ij : ∀ i j : Fin d, ω j i = -ω i j := fun i j => by
      have := congr_fun (congr_fun hω_anti i) j
      simpa [Matrix.transpose_apply] using this
    have hBij : ∀ i j : Fin d, B i j = (θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j + σ i j + ω i j := by
      intro i j
      have := congr_fun (congr_fun hdecomp i) j
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using this
    have hB2_expand : (B * B).trace =
        ∑ i : Fin d, ∑ j : Fin d,
          (((θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 +
            2 * (θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j * σ i j +
            (σ i j) ^ 2 - (ω i j) ^ 2) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hBij i j, hBij j i, hσ_ij i j, hω_ij i j]
      have hone : (1 : Matrix (Fin d) (Fin d) ℝ) j i = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        simp [Matrix.one_apply, eq_comm]
      rw [hone]
      ring
    rw [hB2_expand]
    have hterm1 : (∑ i : Fin d, ∑ j : Fin d, ((θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2) =
        θ ^ 2 / (d : ℝ) := by
      have hrow : ∀ i : Fin d, (∑ j : Fin d, ((θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2) =
          (θ / (d : ℝ)) ^ 2 := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp [Matrix.one_apply]
        · intro j _ hji; simp [Matrix.one_apply, hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_ne]
    have hterm2 : (∑ i : Fin d, ∑ j : Fin d,
        2 * (θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j * σ i j) = 0 := by
      have hrow : ∀ i : Fin d, (∑ j : Fin d,
          2 * (θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j * σ i j) =
          2 * (θ / (d : ℝ)) * σ i i := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp [Matrix.one_apply]
        · intro j _ hji; simp [Matrix.one_apply, hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hrow, ← Finset.mul_sum]
      have htr0 : ∑ i : Fin d, σ i i = 0 := by simpa [Matrix.trace, Matrix.diag_apply] using hσ_tr
      rw [htr0, mul_zero]
    have hsplit : (∑ i : Fin d, ∑ j : Fin d,
        (((θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 +
          2 * (θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j * σ i j +
          (σ i j) ^ 2 - (ω i j) ^ 2)) =
        (∑ i : Fin d, ∑ j : Fin d, ((θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2) +
        (∑ i : Fin d, ∑ j : Fin d, 2 * (θ / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j * σ i j) +
        (∑ i : Fin d, ∑ j : Fin d, (σ i j) ^ 2) -
        (∑ i : Fin d, ∑ j : Fin d, (ω i j) ^ 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, hterm1, hterm2]
    unfold frobNormSq
    ring
  refine ⟨hdecomp, hσ_sym, hσ_tr, hω_anti, hω_tr, frobNormSq_nonneg _, frobNormSq_nonneg _, htrB2, ?_⟩
  intro hsym
  have hω0 : vorticityTensor B = 0 := by
    unfold vorticityTensor
    rw [hsym, sub_self, smul_zero]
  have hfω0 : frobNormSq (vorticityTensor B) = 0 := (frobNormSq_eq_zero_iff _).mpr hω0
  refine ⟨hω0, hfω0, ?_⟩
  intro Rkk hRkk
  have hfσ : 0 ≤ frobNormSq (shearTensor B) := frobNormSq_nonneg _
  rw [htrB2, hfω0, sub_zero]
  constructor
  · linarith
  · constructor
    · intro heq
      have hsum0 : frobNormSq (shearTensor B) + Rkk = 0 := by linarith
      have hf0 : frobNormSq (shearTensor B) = 0 := by linarith
      have hR0 : Rkk = 0 := by linarith
      exact ⟨(frobNormSq_eq_zero_iff _).mp hf0, hR0⟩
    · rintro ⟨hσ0, rfl⟩
      rw [(frobNormSq_eq_zero_iff _).mpr hσ0]
      ring

/-! ## 2. Riccati finite-affine-parameter focusing comparison lemma -/

theorem eqConjugatePointFocusing : EqConjugatePointFocusing := by
  intro d θ₀ hd hθ₀
  have hstar_pos : 0 < -(d / θ₀) := by
    have : d / θ₀ < 0 := div_neg_of_pos_of_neg hd hθ₀
    linarith
  constructor
  · intro L θ θ' hL h0 hdiff
    have hcont : ContinuousOn θ (Icc 0 L) :=
      fun s hs => (hdiff s hs).1.continuousAt.continuousWithinAt
    have hanti : AntitoneOn θ (Icc 0 L) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) hcont ?_ ?_
      · intro s hs
        exact (hdiff s (interior_subset hs)).1.differentiableAt.differentiableWithinAt
      · intro s hs
        have hmem := interior_subset hs
        rw [(hdiff s hmem).1.deriv]
        have hsq : 0 ≤ θ s ^ 2 / d := div_nonneg (sq_nonneg _) hd.le
        linarith [(hdiff s hmem).2]
    have hneg : ∀ s ∈ Icc 0 L, θ s ≤ θ₀ ∧ θ s < 0 := by
      intro s hs
      have hle : θ s ≤ θ 0 := hanti (left_mem_Icc.mpr hL) hs hs.1
      rw [h0] at hle
      exact ⟨hle, lt_of_le_of_lt hle hθ₀⟩
    let g : ℝ → ℝ := fun s => (θ s)⁻¹ - s / d
    have hg_deriv : ∀ s ∈ Icc 0 L,
        HasDerivAt g (-(θ' s / θ s ^ 2) - 1 / d) s := by
      intro s hs
      have hθne : θ s ≠ 0 := (hneg s hs).2.ne
      have hinv : HasDerivAt (fun t => (θ t)⁻¹) (-(θ' s) / θ s ^ 2) s :=
        (hdiff s hs).1.inv hθne
      have hlin : HasDerivAt (fun t => t / d) (1 / d) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' s).div_const d
      convert hinv.sub hlin using 1
      ring
    have hg_mono : MonotoneOn g (Icc 0 L) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
        (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt) ?_ ?_
      · intro s hs
        exact (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hmem := interior_subset hs
        rw [(hg_deriv s hmem).deriv]
        have hθ2 : 0 < θ s ^ 2 := sq_pos_of_ne_zero (hneg s hmem).2.ne
        have hineq : -(θ' s) ≥ θ s ^ 2 / d := by linarith [(hdiff s hmem).2]
        have hdiv : -(θ' s / θ s ^ 2) ≥ (θ s ^ 2 / d) / θ s ^ 2 := by
          have : -(θ' s / θ s ^ 2) = -(θ' s) / θ s ^ 2 := by ring
          rw [this]
          exact div_le_div_of_nonneg_right hineq hθ2.le
        have hsimp : (θ s ^ 2 / d) / θ s ^ 2 = 1 / d := by field_simp [(hneg s hmem).2.ne, hd.ne']
        linarith
    have hinv_bound : ∀ s ∈ Icc 0 L, θ₀⁻¹ + s / d ≤ (θ s)⁻¹ := by
      intro s hs
      have hle : g 0 ≤ g s := hg_mono (left_mem_Icc.mpr hL) hs hs.1
      dsimp only [g] at hle
      rw [h0, zero_div, sub_zero] at hle
      linarith
    have hL_lt : L < -(d / θ₀) := by
      by_contra hge
      push Not at hge
      have hboundL := hinv_bound L (right_mem_Icc.mpr hL)
      have hθL_neg : θ L < 0 := (hneg L (right_mem_Icc.mpr hL)).2
      have hinvL_neg : (θ L)⁻¹ < 0 := inv_lt_zero.mpr hθL_neg
      have hnonneg : 0 ≤ θ₀⁻¹ + L / d := by
        have h1 : -(d / θ₀) / d ≤ L / d := div_le_div_of_nonneg_right hge hd.le
        have h2 : -(d / θ₀) / d = -(θ₀⁻¹) := by field_simp [hd.ne', hθ₀.ne]
        linarith
      linarith
    refine ⟨hL_lt, fun s hs => ?_⟩
    have hnegs := hneg s hs
    have hinvs := hinv_bound s hs
    refine ⟨hnegs.1, hnegs.2, hinvs, ?_⟩
    have hden_pos : 0 < 1 + (θ₀ / d) * s := by
      have hs_lt : s < -(d / θ₀) := lt_of_le_of_lt hs.2 hL_lt
      have hmul : (θ₀ / d) * (-(d / θ₀)) < (θ₀ / d) * s :=
        mul_lt_mul_of_neg_left hs_lt (div_neg_of_neg_of_pos hθ₀ hd)
      have heq : (θ₀ / d) * (-(d / θ₀)) = -1 := by field_simp [hd.ne', hθ₀.ne]
      linarith
    have hrew : θ₀⁻¹ + s / d = (1 + (θ₀ / d) * s) / θ₀ := by
      field_simp [hd.ne', hθ₀.ne]
    rw [hrew] at hinvs
    have hpos_mul : (1 + (θ₀ / d) * s) / θ₀ < 0 := div_neg_of_pos_of_neg hden_pos hθ₀
    have hcross : θ s * ((1 + (θ₀ / d) * s) / θ₀) ≥ θ s * (θ s)⁻¹ :=
      mul_le_mul_of_nonpos_left hinvs hnegs.2.le
    rw [mul_inv_cancel₀ hnegs.2.ne] at hcross
    have hmul2 : θ s * (1 + (θ₀ / d) * s) ≤ θ₀ := by
      have hstep := mul_le_mul_of_nonpos_right hcross hθ₀.le
      have hsimp : θ s * ((1 + (θ₀ / d) * s) / θ₀) * θ₀ = θ s * (1 + (θ₀ / d) * s) := by
        field_simp [hθ₀.ne]
      linarith
    unfold focusingModel
    exact (le_div_iff₀ hden_pos).mpr hmul2
  · refine ⟨?_, ?_, ?_⟩
    · simp [focusingModel]
    · intro s hs
      have hden_pos : 0 < 1 + (θ₀ / d) * s := by
        have hmul : (θ₀ / d) * (-(d / θ₀)) < (θ₀ / d) * s :=
          mul_lt_mul_of_neg_left hs.2 (div_neg_of_neg_of_pos hθ₀ hd)
        have heq : (θ₀ / d) * (-(d / θ₀)) = -1 := by field_simp [hd.ne', hθ₀.ne]
        linarith
      have hden_d : HasDerivAt (fun t => 1 + (θ₀ / d) * t) (θ₀ / d) s := by
        convert (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id' s).const_mul (θ₀ / d)) using 1
        ring
      have hq : HasDerivAt (focusingModel d θ₀)
          ((0 * (1 + (θ₀ / d) * s) - θ₀ * (θ₀ / d)) / (1 + (θ₀ / d) * s) ^ 2) s := by
        unfold focusingModel
        exact (hasDerivAt_const s θ₀).div hden_d hden_pos.ne'
      convert hq using 1
      unfold focusingModel
      field_simp [hd.ne', hden_pos.ne']
      ring
    · have hlin_tendsto : Tendsto (fun s : ℝ => 1 + (θ₀ / d) * s) (𝓝[<] (-(d / θ₀))) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : Continuous (fun s : ℝ => 1 + (θ₀ / d) * s) := by fun_prop
          have hval : 1 + (θ₀ / d) * (-(d / θ₀)) = 0 := by field_simp [hd.ne', hθ₀.ne]; ring
          have hlim : Tendsto (fun s : ℝ => 1 + (θ₀ / d) * s) (𝓝 (-(d / θ₀))) (𝓝 0) := by
            rw [← hval]
            exact hcont.continuousAt.tendsto
          exact hlim.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          have hmul : (θ₀ / d) * (-(d / θ₀)) < (θ₀ / d) * s :=
            mul_lt_mul_of_neg_left hs (div_neg_of_neg_of_pos hθ₀ hd)
          have heq : (θ₀ / d) * (-(d / θ₀)) = -1 := by field_simp [hd.ne', hθ₀.ne]
          show 0 < 1 + (θ₀ / d) * s
          linarith
      have hinv_top : Tendsto (fun s : ℝ => (1 + (θ₀ / d) * s)⁻¹) (𝓝[<] (-(d / θ₀))) atTop :=
        tendsto_inv_nhdsGT_zero.comp hlin_tendsto
      have hbot := Filter.Tendsto.const_mul_atTop_of_neg hθ₀ hinv_top
      have hfn : focusingModel d θ₀ = fun s => θ₀ * (1 + (θ₀ / d) * s)⁻¹ := by
        funext s; simp [focusingModel, div_eq_mul_inv]
      rw [hfn]
      exact hbot

/-! ## 3. Trapped round spheres (setting of Penrose 1965) in Eddington–Finkelstein & Oppenheimer–Snyder -/

theorem eqPenroseTrappedFocusing : EqPenroseTrappedFocusing := by
  refine ⟨?_, ?_, ?_⟩
  · intro α y hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [efLineElem, gEF, efNullIn, Fin.sum_univ_four]
    · simp [efLineElem, gEF, efNullOut, Fin.sum_univ_four]; ring
    · simp [efInner, gEF, efNullIn, efNullOut, Fin.sum_univ_four]
    · simp [efInner, gEF, efNullIn, Fin.sum_univ_four]
    · simp [efInner, gEF, efNullIn, Fin.sum_univ_four]
    · simp [efInner, gEF, efNullOut, Fin.sum_univ_four]
    · simp [efInner, gEF, efNullOut, Fin.sum_univ_four]
    · unfold sphereArea efNullExpansionIn
      have hsub : HasDerivAt (fun s : ℝ => y 0 - s) (-1) 0 := by
        convert (hasDerivAt_const (0 : ℝ) (y 0)).sub (hasDerivAt_id' (0 : ℝ)) using 1; ring
      have hsq : HasDerivAt (fun s : ℝ => (y 0 - s) ^ 2) (2 * (y 0 - 0) * (-1)) 0 := by
        convert hsub.pow 2 using 1; ring
      convert hsq.const_mul (4 * Real.pi) using 1
      field_simp [hr.ne']; ring
    · unfold sphereArea efNullExpansionOut
      have hlin : HasDerivAt (fun s : ℝ => y 0 + s * ((1 - α / y 0) / 2)) ((1 - α / y 0) / 2) 0 := by
        convert (hasDerivAt_const (0 : ℝ) (y 0)).add ((hasDerivAt_id' (0 : ℝ)).mul_const ((1 - α / y 0) / 2)) using 1
        ring
      have hsq : HasDerivAt (fun s : ℝ => (y 0 + s * ((1 - α / y 0) / 2)) ^ 2)
          (2 * (y 0 + 0 * ((1 - α / y 0) / 2)) * ((1 - α / y 0) / 2)) 0 := by
        convert hlin.pow 2 using 1; ring
      convert hsq.const_mul (4 * Real.pi) using 1
      field_simp [hr.ne']; ring
  · intro α hα
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      have hr_pos : 0 < r := lt_trans hα hr
      unfold efNullExpansionIn efNullExpansionOut
      refine ⟨?_, ?_⟩
      · have : 0 < 2 / r := div_pos two_pos hr_pos
        linarith
      · have h1 : 0 < 1 - α / r := by
          rw [sub_pos, div_lt_one hr_pos]
          exact hr
        exact div_pos h1 hr_pos
    · unfold efNullExpansionIn efNullExpansionOut
      refine ⟨rfl, ?_, ?_⟩
      · have : 0 < 2 / α := div_pos two_pos hα
        linarith
      · rw [div_self hα.ne', sub_self, zero_div]
    · intro r
      unfold IsTrappedSphere efNullExpansionIn efNullExpansionOut
      constructor
      · rintro ⟨hr, _hin, hout⟩
        refine ⟨hr, ?_⟩
        have hnum : 1 - α / r < 0 := by
          by_contra hge
          push Not at hge
          have : 0 ≤ (1 - α / r) / r := div_nonneg hge hr.le
          linarith
        have hlt : 1 < α / r := by linarith
        rwa [one_lt_div hr] at hlt
      · rintro ⟨hr, hlt⟩
        refine ⟨hr, ?_, ?_⟩
        · have : 0 < 2 / r := div_pos two_pos hr
          linarith
        · have hnum : 1 - α / r < 0 := by
            have : 1 < α / r := (one_lt_div hr).mpr hlt
            linarith
          exact div_neg_of_neg_of_pos hnum hr
    · intro r hr hlt
      have hsub_pos : 0 < α - r := sub_pos.mpr hlt
      have hout_neg : efNullExpansionOut α r < 0 := by
        unfold efNullExpansionOut
        have : 1 < α / r := (one_lt_div hr).mpr hlt
        exact div_neg_of_neg_of_pos (by linarith) hr
      have hb_in : -(2 / efNullExpansionIn r) = r := by
        unfold efNullExpansionIn; field_simp [hr.ne']
      have hb_out : -(2 / efNullExpansionOut α r) = 2 * r ^ 2 / (α - r) := by
        unfold efNullExpansionOut
        have hrew : (1 - α / r) / r = -((α - r) / r ^ 2) := by
          field_simp [hr.ne']; ring
        rw [hrew]
        field_simp [hr.ne', hsub_pos.ne']
      refine ⟨hb_in, hb_out, div_pos (by positivity) hsub_pos, ?_⟩
      intro L θ θ' hL h0 hdiff
      have hfoc := (eqConjugatePointFocusing 2 (efNullExpansionOut α r) two_pos hout_neg).1 L θ θ' hL h0 hdiff
      rw [hb_out] at hfoc
      exact hfoc.1
  · intro a₀ χ₀ ha₀ hχ₀
    have hs_pos : 0 < Real.sin χ₀ := Real.sin_pos_of_pos_of_lt_pi hχ₀.1 (lt_trans hχ₀.2 (by linarith [Real.pi_pos]))
    have hηh_mem : osHorizonAngle χ₀ ∈ Ioo 0 Real.pi := by
      unfold osHorizonAngle
      exact ⟨by linarith [hχ₀.2], by linarith [hχ₀.1]⟩
    have hα_pos : 0 < 2 * osMass a₀ χ₀ := by unfold osMass; positivity
    have hR_at_ηh : osSurfaceRadius a₀ χ₀ (osHorizonAngle χ₀) = 2 * osMass a₀ χ₀ := by
      unfold osSurfaceRadius osScale osMass osHorizonAngle
      rw [Real.cos_pi_sub, Real.cos_two_mul']
      have hcs : Real.cos χ₀ ^ 2 = 1 - Real.sin χ₀ ^ 2 := by linarith [Real.sin_sq_add_cos_sq χ₀]
      rw [hcs]; ring
    have hcos_gt : ∀ η ∈ Ioo 0 (osHorizonAngle χ₀), Real.cos (osHorizonAngle χ₀) < Real.cos η := by
      intro η hη
      exact Real.strictAntiOn_cos ⟨hη.1.le, (lt_trans hη.2 hηh_mem.2).le⟩ ⟨hηh_mem.1.le, hηh_mem.2.le⟩ hη.2
    have hcos_lt : ∀ η ∈ Ioo (osHorizonAngle χ₀) Real.pi, Real.cos η < Real.cos (osHorizonAngle χ₀) := by
      intro η hη
      exact Real.strictAntiOn_cos ⟨hηh_mem.1.le, hηh_mem.2.le⟩ ⟨(lt_trans hηh_mem.1 hη.1).le, hη.2.le⟩ hη.1
    have hcoeff : 0 < (a₀ / 2) * Real.sin χ₀ := by positivity
    refine ⟨?_, ?_, ?_⟩
    · intro η hη
      have hR_gt : 2 * osMass a₀ χ₀ < osSurfaceRadius a₀ χ₀ η := by
        rw [← hR_at_ηh]
        unfold osSurfaceRadius osScale
        have hlt := hcos_gt η hη
        have h1 : (a₀ / 2) * (1 + Real.cos (osHorizonAngle χ₀)) * Real.sin χ₀ =
            ((a₀ / 2) * Real.sin χ₀) * (1 + Real.cos (osHorizonAngle χ₀)) := by ring
        have h2 : (a₀ / 2) * (1 + Real.cos η) * Real.sin χ₀ =
            ((a₀ / 2) * Real.sin χ₀) * (1 + Real.cos η) := by ring
        rw [h1, h2]
        nlinarith [hcoeff, hlt]
      have hR_pos : 0 < osSurfaceRadius a₀ χ₀ η := lt_trans hα_pos hR_gt
      unfold efNullExpansionOut
      exact div_pos (sub_pos.mpr ((div_lt_one hR_pos).mpr hR_gt)) hR_pos
    · rw [hR_at_ηh]
      unfold efNullExpansionOut
      rw [div_self hα_pos.ne', sub_self, zero_div]
    · intro η hη
      have hR_lt : osSurfaceRadius a₀ χ₀ η < 2 * osMass a₀ χ₀ := by
        rw [← hR_at_ηh]
        unfold osSurfaceRadius osScale
        have hlt := hcos_lt η hη
        have h1 : (a₀ / 2) * (1 + Real.cos (osHorizonAngle χ₀)) * Real.sin χ₀ =
            ((a₀ / 2) * Real.sin χ₀) * (1 + Real.cos (osHorizonAngle χ₀)) := by ring
        have h2 : (a₀ / 2) * (1 + Real.cos η) * Real.sin χ₀ =
            ((a₀ / 2) * Real.sin χ₀) * (1 + Real.cos η) := by ring
        rw [h1, h2]
        nlinarith [hcoeff, hlt]
      have hR_pos : 0 < osSurfaceRadius a₀ χ₀ η := by
        unfold osSurfaceRadius osScale
        have hc : -1 < Real.cos η := by
          have := Real.strictAntiOn_cos ⟨(lt_trans hηh_mem.1 hη.1).le, hη.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hη.2
          simpa [Real.cos_pi] using this
        have h2 : (a₀ / 2) * (1 + Real.cos η) * Real.sin χ₀ =
            ((a₀ / 2) * Real.sin χ₀) * (1 + Real.cos η) := by ring
        rw [h2]
        nlinarith [hcoeff, hc]
      unfold IsTrappedSphere efNullExpansionIn efNullExpansionOut
      refine ⟨hR_pos, ?_, ?_⟩
      · have : 0 < 2 / osSurfaceRadius a₀ χ₀ η := div_pos two_pos hR_pos
        linarith
      · have : 1 < 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η := (one_lt_div hR_pos).mpr hR_lt
        exact div_neg_of_neg_of_pos (by linarith) hR_pos

end Einstein1965.Penrose
