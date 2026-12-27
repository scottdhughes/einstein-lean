import EinsteinFormal.Elektrodynamik1905.Statements13b
import EinsteinFormal.Elektrodynamik1905.Proofs18

/-!
# Proof of leg 13b: a moving rigid body of any shape (1905, p. 903)

`kSpace V v t` is (x, y, z) ↦ (β(x − vt), y, z) (`eq917Charge`), so the region in K is the image of the body under the inverse map, and
its projections to the axes are those of the body, the first one scaled by √(1 − (v/V)²) and shifted by vt. The diameter of a set
of numbers is multiplied by the scale and does not change under the shift.
-/

namespace Einstein1905.Elektrodynamik

private lemma regionK_eq_image {V v : ℝ} (hv : |v| < V) (t : ℝ) (B : Set (Fin 3 → ℝ)) :
    regionK V v B t
      = (fun p : Fin 3 → ℝ => ![Real.sqrt (1 - (v / V) ^ 2) * p 0 + v * t, p 1, p 2]) '' B := by
  have hs : 0 < Real.sqrt (1 - (v / V) ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hv)
  have hb : beta V v * Real.sqrt (1 - (v / V) ^ 2) = 1 := one_div_mul_cancel hs.ne'
  ext w
  simp only [regionK, Set.mem_preimage, Set.mem_image, (eq917Charge V v hv).1]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linear_combination (w 0 - v * t) * hb
    · simp
    · simp
  · rintro ⟨p, hp, rfl⟩
    convert hp using 1
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linear_combination p 0 * hb
    · simp
    · simp

private lemma diam_image_mul_add (s c : ℝ) (A : Set ℝ) :
    Metric.diam ((fun x : ℝ => s * x + c) '' A) = |s| * Metric.diam A := by
  have h : (fun x : ℝ => s * x + c) = (fun x : ℝ => x + c) ∘ (fun x : ℝ => s • x) := by
    funext x
    simp
  rw [h, Set.image_comp, Set.image_smul, (isometry_add_right c).diam_image, diam_smul₀, Real.norm_eq_abs]

private lemma isBounded_image_mul_add (s c : ℝ) {A : Set ℝ} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded ((fun x : ℝ => s * x + c) '' A) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
  refine isBounded_iff_forall_norm_le.mpr ⟨|s| * R + |c|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hR x hx
  rw [Real.norm_eq_abs] at h1 ⊢
  calc |s * x + c| ≤ |s * x| + |c| := abs_add_le _ _
    _ = |s| * |x| + |c| := by rw [abs_mul]
    _ ≤ |s| * R + |c| := by gcongr

/-- The three projections of the region of K, for a body bounded or not. -/
private lemma proj_regionK {V v : ℝ} (hv : |v| < V) (t : ℝ) (B : Set (Fin 3 → ℝ)) :
    (fun w : Fin 3 → ℝ => w 0) '' regionK V v B t
        = (fun x : ℝ => Real.sqrt (1 - (v / V) ^ 2) * x + v * t) '' ((fun w : Fin 3 → ℝ => w 0) '' B)
      ∧ (fun w : Fin 3 → ℝ => w 1) '' regionK V v B t = (fun w : Fin 3 → ℝ => w 1) '' B
      ∧ (fun w : Fin 3 → ℝ => w 2) '' regionK V v B t = (fun w : Fin 3 → ℝ => w 2) '' B := by
  rw [regionK_eq_image hv]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Set.image_image]

private lemma extent_regionK {V v : ℝ} (hv : |v| < V) (t : ℝ) (B : Set (Fin 3 → ℝ)) :
    extent 0 (regionK V v B t) = Real.sqrt (1 - (v / V) ^ 2) * extent 0 B := by
  unfold extent
  rw [(proj_regionK hv t B).1, diam_image_mul_add, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem eq903Body : Eq903Body := by
  refine ⟨fun V v t B hv => regionK_eq_image hv t B, ?_, ?_, ?_⟩
  · intro V v t B hv hB
    have hB' := Bornology.forall_isBounded_image_eval_iff.mpr hB
    obtain ⟨h0, h1, h2⟩ := proj_regionK hv t B
    refine ⟨?_, extent_regionK hv t B, ?_, ?_⟩
    · refine Bornology.forall_isBounded_image_eval_iff.mp fun i => ?_
      fin_cases i
      · show Bornology.IsBounded ((fun w : Fin 3 → ℝ => w 0) '' regionK V v B t)
        rw [h0]
        exact isBounded_image_mul_add _ _ (hB' 0)
      · show Bornology.IsBounded ((fun w : Fin 3 → ℝ => w 1) '' regionK V v B t)
        rw [h1]
        exact hB' 1
      · show Bornology.IsBounded ((fun w : Fin 3 → ℝ => w 2) '' regionK V v B t)
        rw [h2]
        exact hB' 2
    · unfold extent
      rw [h1]
    · unfold extent
      rw [h2]
  · intro V v v' t t' B hvv hv' _ hpos
    have hv : |v| < V := hvv.trans hv'
    have hV : 0 < V := V_pos_of_abs_lt hv
    rw [extent_regionK hv, extent_regionK hv']
    refine mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (one_sub_sq_pos hv').le ?_) hpos
    have h : (v / V) ^ 2 < (v' / V) ^ 2 := by
      rw [sq_lt_sq, abs_div, abs_div]
      exact div_lt_div_of_pos_right hvv (abs_pos.mpr hV.ne')
    linarith
  · intro V t B hV _
    have hev : (fun v => Real.sqrt (1 - (v / V) ^ 2) * extent 0 B)
        =ᶠ[nhdsWithin V (Set.Iio V)] fun v => extent 0 (regionK V v B t) := by
      filter_upwards [Ioo_mem_nhdsLT (show -V < V by linarith)] with v hv
      exact (extent_regionK (abs_lt.mpr hv) t B).symm
    have hc : Continuous fun v : ℝ => Real.sqrt (1 - (v / V) ^ 2) * extent 0 B := by fun_prop
    have h0 : Real.sqrt (1 - (V / V) ^ 2) * extent 0 B = 0 := by
      rw [div_self hV.ne']
      simp
    have ht := (hc.tendsto V).mono_left (nhdsWithin_le_nhds (s := Set.Iio V))
    rw [h0] at ht
    exact ht.congr' hev

end Einstein1905.Elektrodynamik
