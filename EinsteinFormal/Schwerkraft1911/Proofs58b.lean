import EinsteinFormal.Schwerkraft1911.Statements58

namespace Einstein1911.Schwerkraft

/-!
# Proofs (part b): `Eq3`, `Eq907`, `Eq907Nach3` of leg 58

A. Einstein, *Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes*, Annalen der Physik 35 (1911), pp.
906–907. The statements are in `Statements58.lean`; this file only proves them.
-/

open Einstein1915.Nov4 (Pt pd)
open Filter
open scoped Topology

/-! ### (3), p. 906 -/

theorem eq3 : Eq3 := by
  intro c₀ hc0
  have hne : c₀ ≠ 0 := hc0.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (i)
    intro Φ
    simp only [c3]
    field_simp
  · -- (ii)
    have h : HasDerivAt (fun Φ : ℝ => c₀ * (1 + Φ / c₀ ^ 2)) (c₀ * (1 / c₀ ^ 2)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).div_const (c₀ ^ 2)).const_add 1).const_mul c₀
    show HasDerivAt (fun Φ : ℝ => c₀ * (1 + Φ / c₀ ^ 2)) (1 / c₀) 0
    exact h.congr_deriv (by field_simp)
  · -- (iii)
    intro f hfc hf0 hfeq
    rw [hasDerivAt_iff_tendsto_slope]
    have hT : Tendsto f (𝓝[≠] 0) (𝓝 c₀) := by
      have := hfc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      rwa [hf0] at this
    have hlim : Tendsto (fun Φ => c₀ / f Φ ^ 2) (𝓝[≠] 0) (𝓝 (1 / c₀)) := by
      have := (tendsto_const_nhds (x := c₀)).div (hT.pow 2) (by positivity)
      convert this using 2
      field_simp
    refine Tendsto.congr' ?_ hlim
    filter_upwards [hfeq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with Φ hΦ hΦ0
    have hΦ0' : Φ ≠ 0 := hΦ0
    have hfz : f Φ ≠ 0 := by
      intro h
      rw [h] at hΦ
      simp [c3] at hΦ
      linarith
    simp only [c3] at hΦ
    rw [slope_def_field, hf0, sub_zero, eq_div_iff hΦ0']
    linear_combination (-1 : ℝ) * hΦ
  · -- (iv)
    let G : ℝ → ℝ := fun c => c ^ 2 * (c - c₀) / c₀
    have hG : HasStrictDerivAt G c₀ c₀ := by
      have h1 := (((hasStrictDerivAt_id (x := c₀)).fun_pow 2).fun_mul
        ((hasStrictDerivAt_id (x := c₀)).sub_const c₀)).div_const c₀
      refine h1.congr_deriv ?_
      simp only [id, Nat.cast_ofNat, sub_self, mul_zero, zero_add, mul_one]
      field_simp
    have hG0 : G c₀ = 0 := by simp [G]
    have hcont : ContinuousAt (hG.localInverse G c₀ c₀ hne) 0 := by
      have := (hG.to_localInverse hne).hasDerivAt.continuousAt
      rwa [hG0] at this
    have hF0 : hG.localInverse G c₀ c₀ hne 0 = c₀ := by
      have := (hG.eventually_left_inverse hne).self_of_nhds
      rwa [hG0] at this
    have hev : ∀ᶠ Φ in 𝓝 0, G (hG.localInverse G c₀ c₀ hne Φ) = Φ := by
      have := hG.eventually_right_inverse hne
      rwa [hG0] at this
    refine ⟨hG.localInverse G c₀ c₀ hne, hcont, hF0, ?_⟩
    filter_upwards [hev] with Φ hΦ
    set y := hG.localInverse G c₀ c₀ hne Φ with hy
    have hyz : y ≠ 0 := by
      intro h
      have hΦ0 : Φ = 0 := by
        rw [← hΦ, h]
        simp [G]
      rw [hy, hΦ0, hF0] at h
      exact hne h
    simp only [G] at hΦ
    simp only [c3]
    field_simp at hΦ ⊢
    linear_combination hΦ
  · -- (v)
    intro Φ c hc h1 h2
    simp only [c3] at h1 h2
    field_simp at h1 h2
    have h3 : (c - c₀) ^ 2 * (c + c₀) = 0 := by linear_combination h1 - c₀ * h2
    have h4 : c = c₀ := by
      rcases mul_eq_zero.1 h3 with h | h
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
        linarith
      · linarith
    subst h4
    linear_combination -h2

/-! ### Huygens' principle, p. 907 -/

theorem eq907 : Eq907 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i)
    intro c₁ c₂ t ht
    rw [div_one, Real.sin_arcsin (abs_le.1 ht).1 (abs_le.1 ht).2]
    ring
  · -- (ii)
    intro c₁ c₂
    have hlin : HasDerivAt (fun t : ℝ => (c₁ - c₂) * t / 1) ((c₁ - c₂) * 1 / 1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul (c₁ - c₂)).div_const 1
    have h0 : HasDerivAt Real.arcsin (1 / √(1 - ((c₁ - c₂) * 0 / 1) ^ 2)) ((c₁ - c₂) * 0 / 1) :=
      Real.hasDerivAt_arcsin (by norm_num) (by norm_num)
    refine (h0.comp (0 : ℝ) hlin).congr_deriv ?_
    simp
  · -- (iii)
    intro c n x hc
    have hin : HasDerivAt (fun d : ℝ => x + d • n) ((1 : ℝ) • n) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const n).const_add x
    have hc' : HasFDerivAt c (fderiv ℝ c x) (x + (0 : ℝ) • n) := by
      simpa using hc.hasFDerivAt
    have hcomp := hc'.comp_hasDerivAt (0 : ℝ) hin
    refine ((hasDerivAt_const (0 : ℝ) (c x)).fun_sub hcomp).congr_deriv ?_
    simp [dn]
  · -- (iv)
    intro c n x dt hcx
    simp only [kruemm]
    field_simp

/-! ### (3) in Huygens' principle, p. 907 -/

private lemma p58b_cFeld_eq (c₀ : ℝ) (hc : c₀ ≠ 0) (Ψ : Pt → ℝ) :
    cFeld c₀ Ψ = fun y => c₀ + 1 / c₀ * Ψ y := by
  funext y
  simp only [cFeld, c3]
  field_simp

private lemma p58b_kruemm (c₀ : ℝ) (hc : c₀ ≠ 0) (Ψ : Pt → ℝ) (n x : Pt)
    (hΨ : DifferentiableAt ℝ Ψ x) :
    kruemm (cFeld c₀ Ψ) n x = -(1 / (c₀ + 1 / c₀ * Ψ x)) * (1 / c₀ * dn Ψ n x) := by
  have hd : HasFDerivAt (cFeld c₀ Ψ) ((1 / c₀) • fderiv ℝ Ψ x) x := by
    rw [p58b_cFeld_eq c₀ hc Ψ]
    exact (hΨ.hasFDerivAt.const_mul (1 / c₀)).const_add c₀
  simp only [kruemm, dn]
  rw [hd.fderiv, p58b_cFeld_eq c₀ hc Ψ]
  simp

private lemma p58b_dn_const_mul (Φ : Pt → ℝ) (n x : Pt) (hΦ : DifferentiableAt ℝ Φ x) (lam : ℝ) :
    dn (fun y => lam * Φ y) n x = lam * dn Φ n x := by
  simp only [dn]
  rw [(hΦ.hasFDerivAt.const_mul lam).fderiv]
  simp

theorem eq907Nach3 : Eq907Nach3 := by
  intro c₀ Φ n x hc0 hΦ
  have hne : c₀ ≠ 0 := hc0.ne'
  have hlam : ∀ lam : ℝ, kruemm (cFeld c₀ (fun y => lam * Φ y)) n x
      = -(1 / (c₀ + 1 / c₀ * (lam * Φ x))) * (1 / c₀ * (lam * dn Φ n x)) := by
    intro lam
    rw [p58b_kruemm c₀ hne _ n x (hΦ.const_mul lam), p58b_dn_const_mul Φ n x hΦ lam]
  have hA : HasDerivAt (fun lam : ℝ => c₀ + 1 / c₀ * (lam * Φ x)) (1 / c₀ * (1 * Φ x)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (Φ x)).const_mul (1 / c₀)).const_add c₀
  have hA0 : c₀ + 1 / c₀ * ((0 : ℝ) * Φ x) ≠ 0 := by simpa using hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i), (ii)
    intro hsum
    have hfac : c₀ ^ 2 + Φ x = c₀ * (c₀ + 1 / c₀ * Φ x) := by
      field_simp
    have hA' : c₀ + 1 / c₀ * Φ x ≠ 0 := by
      rw [hfac] at hsum
      exact right_ne_zero_of_mul hsum
    have hk : kruemm (cFeld c₀ Φ) n x = -dn Φ n x / (c₀ ^ 2 + Φ x) := by
      rw [p58b_kruemm c₀ hne Φ n x hΦ, hfac]
      field_simp
    refine ⟨?_, ?_⟩
    · rw [hk, congrFun (p58b_cFeld_eq c₀ hne Φ) x, hfac]
      field_simp
    · rw [hk]
      constructor
      · intro h
        field_simp at h
        have : Φ x * dn Φ n x = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
      · rintro (h | h)
        · rw [h]
          ring
        · rw [h]
          simp
  · -- λ = 0
    rw [hlam 0]
    simp
  · -- (iii)
    have hB : HasDerivAt (fun lam : ℝ => 1 / c₀ * (lam * dn Φ n x)) (1 / c₀ * (1 * dn Φ n x)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul_const (dn Φ n x)).const_mul (1 / c₀)
    have hinv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hA hA0
    have htot := hinv.fun_neg.fun_mul hB
    rw [show (fun lam : ℝ => kruemm (cFeld c₀ (fun y => lam * Φ y)) n x)
        = fun lam : ℝ => -(1 / (c₀ + 1 / c₀ * (lam * Φ x))) * (1 / c₀ * (lam * dn Φ n x)) from
        funext hlam]
    convert htot using 1
    field_simp
    ring
  · -- (iv)
    have hcf : ∀ lam : ℝ, cFeld c₀ (fun y => lam * Φ y) x = c₀ + 1 / c₀ * (lam * Φ x) := by
      intro lam
      exact congrFun (p58b_cFeld_eq c₀ hne _) x
    have hB : HasDerivAt (fun lam : ℝ => lam * dn Φ n x) (1 * dn Φ n x) 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul_const (dn Φ n x)
    have hsq := hA.fun_pow 2
    have hsq0 : (c₀ + 1 / c₀ * ((0 : ℝ) * Φ x)) ^ 2 ≠ 0 := pow_ne_zero 2 hA0
    have hinv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hsq hsq0
    have htot := hinv.fun_neg.fun_mul hB
    rw [show (fun lam : ℝ => -(1 / cFeld c₀ (fun y => lam * Φ y) x ^ 2)
          * dn (fun y => lam * Φ y) n x)
        = fun lam : ℝ => -(1 / (c₀ + 1 / c₀ * (lam * Φ x)) ^ 2) * (lam * dn Φ n x) from
        funext fun lam => by rw [hcf lam, p58b_dn_const_mul Φ n x hΦ lam]]
    convert htot using 1
    field_simp
    ring

end Einstein1911.Schwerkraft
