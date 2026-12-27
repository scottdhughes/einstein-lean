import EinsteinFormal.Lichtquanten1905.Statements64b
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Proofs of leg 64b: Boltzmann's principle and the mean energy quantum (1905, pp. 140–143)

* `eqMeanQuantum1905`: both integrals are Gamma integrals, `3!/(β/T)⁴` and `2!/(β/T)³` up to their constant factors.
* `eqBoltzmannLog1905`: `f(x) = φ(e^{−x}) − φ(1)` is additive on `x ≥ 0` and does not increase, hence linear (comparison of
  `n x` with its integer part); values `W > 1` are reached through `1/W`.
* `boltzmann_needs_monotone`: with a map of `ℝ` to `ℚ` that is additive and not 0 but is 0 at 1, `φ(W) = f(log W)` satisfies
  `φ(W₁W₂) = φ(W₁) + φ(W₂)` for all positive `W₁`, `W₂` and is not of the form `C lg W + konst.`
-/

namespace Einstein1905.Lichtquanten

open MeasureTheory

/-- `∫₀^∞ νⁿ e^{−rν} dν = n!/r^{n+1}`, with the integrability (a non-integrable function has integral 0). -/
private lemma integral_pow_mul_exp_neg (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ν : ℝ => ν ^ n * Real.exp (-(r * ν))) (Set.Ioi 0)
      ∧ ∫ ν in Set.Ioi (0 : ℝ), ν ^ n * Real.exp (-(r * ν)) = (1 / r) ^ (n + 1) * (n.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hr
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast] at h
  have h' : ∫ ν in Set.Ioi (0 : ℝ), ν ^ n * Real.exp (-(r * ν)) = (1 / r) ^ (n + 1) * (n.factorial : ℝ) := by
    rw [h]
    congr 1
    exact_mod_cast Real.rpow_natCast (1 / r) (n + 1)
  refine ⟨?_, h'⟩
  by_contra hn
  rw [integral_undef hn] at h'
  have : 0 < (1 / r) ^ (n + 1) * (n.factorial : ℝ) := by positivity
  exact this.ne h'

theorem eqMeanQuantum1905 : EqMeanQuantum1905 := by
  intro R N α β T hR hN hα hβ hT
  have hr : 0 < β / T := div_pos hβ hT
  obtain ⟨hi3, hv3⟩ := integral_pow_mul_exp_neg 3 hr
  obtain ⟨hi2, hv2⟩ := integral_pow_mul_exp_neg 2 hr
  have e3 : (fun ν => wienDensity α β T ν) = fun ν => α * (ν ^ 3 * Real.exp (-(β / T * ν))) := by
    funext ν
    unfold wienDensity
    rw [show β * ν / T = β / T * ν by ring]
    ring
  have e2 : Set.EqOn (fun ν => N / (R * β * ν) * wienDensity α β T ν)
      (fun ν => N * α / (R * β) * (ν ^ 2 * Real.exp (-(β / T * ν)))) (Set.Ioi 0) := by
    intro ν hν
    have hν' : ν ≠ 0 := (Set.mem_Ioi.mp hν).ne'
    simp only [wienDensity]
    rw [show β * ν / T = β / T * ν by ring]
    field_simp
  have hc2 : IntegrableOn (fun ν : ℝ => N * α / (R * β) * (ν ^ 2 * Real.exp (-(β / T * ν)))) (Set.Ioi 0) :=
    hi2.const_mul (N * α / (R * β))
  have hI2 : IntegrableOn (fun ν => N / (R * β * ν) * wienDensity α β T ν) (Set.Ioi 0) :=
    hc2.congr_fun e2.symm measurableSet_Ioi
  refine ⟨by rw [e3]; exact hi3.const_mul α, hI2, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e2, e3, integral_const_mul, integral_const_mul, hv3, hv2]
  simp only [Nat.factorial, one_div, inv_div, div_pow]
  field_simp
  ring

/-- An additive antitone function on `[0, ∞)` is linear (`n |f(x) − x f(1)| ≤ −f(1)` for every `n`). -/
private lemma linear_of_add_of_antitone {f : ℝ → ℝ}
    (hadd : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → f (x + y) = f x + f y)
    (hanti : ∀ x, 0 ≤ x → ∀ y, x ≤ y → f y ≤ f x) :
    f 1 ≤ 0 ∧ ∀ x, 0 ≤ x → f x = x * f 1 := by
  have h0 : f 0 = 0 := by
    have := hadd 0 le_rfl 0 le_rfl
    rw [add_zero] at this
    linarith
  have hnat (n : ℕ) : ∀ x, 0 ≤ x → f (n * x) = n * f x := by
    intro x hx
    induction n with
    | zero => simp [h0]
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k * x := by positivity
      rw [Nat.cast_succ, add_mul, one_mul, hadd _ hk _ hx, ih]
      ring
  have hc : f 1 ≤ 0 := h0 ▸ hanti 0 le_rfl 1 zero_le_one
  refine ⟨hc, fun x hx => ?_⟩
  have hbound (n : ℕ) : |(n : ℝ) * (f x - x * f 1)| ≤ -f 1 := by
    have hnx : (0 : ℝ) ≤ n * x := by positivity
    have hm1 : ((⌊(n : ℝ) * x⌋₊ : ℕ) : ℝ) ≤ n * x := Nat.floor_le hnx
    have hm2 : (n : ℝ) * x ≤ ((⌊(n : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hfm (m : ℕ) : f m = m * f 1 := by
      simpa using hnat m 1 zero_le_one
    have u1 : (n : ℝ) * f x ≤ ⌊(n : ℝ) * x⌋₊ * f 1 := by
      rw [← hnat n x hx, ← hfm]
      exact hanti _ (Nat.cast_nonneg _) _ hm1
    have u2 : ((⌊(n : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) * f 1 ≤ n * f x := by
      rw [← hnat n x hx, ← hfm]
      exact hanti _ hnx _ hm2
    have u3 : ((⌊(n : ℝ) * x⌋₊ : ℕ) : ℝ) * f 1 ≤ n * x * f 1 + (-f 1) := by
      push_cast at hm2
      nlinarith
    have u4 : (n : ℝ) * x * f 1 + f 1 ≤ ((⌊(n : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) * f 1 := by
      push_cast
      nlinarith
    rw [abs_le]
    constructor <;> linarith
  by_contra hne
  have hd : 0 < |f x - x * f 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (-f 1 / |f x - x * f 1|)
  have h1 := hbound n
  rw [abs_mul, Nat.abs_cast] at h1
  rw [div_lt_iff₀ hd] at hn
  linarith

/-- The functional equation on `(0, 1]`: a monotone `g` with `g(xy) = g(x) + g(y)` there is `C log`, `C ≥ 0`. -/
private lemma log_of_mul_of_monotoneOn {g : ℝ → ℝ} (hmono : MonotoneOn g (Set.Ioc 0 1))
    (hmul : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, g (x * y) = g x + g y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W ∈ Set.Ioc (0 : ℝ) 1, g W = C * Real.log W := by
  have hmem (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  obtain ⟨hc, hlin⟩ := linear_of_add_of_antitone (f := fun x => g (Real.exp (-x)))
    (fun x hx y hy => by
      show g (Real.exp (-(x + y))) = g (Real.exp (-x)) + g (Real.exp (-y))
      rw [neg_add, Real.exp_add]
      exact hmul _ (hmem x hx) _ (hmem y hy))
    (fun x hx y hxy => hmono (hmem y (hx.trans hxy)) (hmem x hx) (Real.exp_le_exp.mpr (by linarith)))
  refine ⟨-g (Real.exp (-1)), by simpa using hc, fun W hW => ?_⟩
  have hl : 0 ≤ -Real.log W := by
    have := Real.log_nonpos hW.1.le hW.2
    linarith
  have h := hlin (-Real.log W) hl
  simp only [neg_neg, Real.exp_log hW.1] at h
  rw [h]
  ring

theorem eqBoltzmannLog1905 : EqBoltzmannLog1905 := by
  intro I hI φ φ₁ φ₂ hmono hfun
  have h1 : (1 : ℝ) ∈ I := by rcases hI with rfl | rfl <;> simp
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ I := by
    rcases hI with rfl | rfl
    · exact subset_rfl
    · exact Set.Ioc_subset_Ioi_self
  have hpos : ∀ W ∈ I, 0 < W := by
    rcases hI with rfl | rfl
    · exact fun W hW => hW.1
    · exact fun W hW => hW
  have e1 : ∀ W ∈ I, φ W = φ₁ W + φ₂ 1 := fun W hW => by simpa using hfun W hW 1 h1
  have e2 : ∀ W ∈ I, φ W = φ₁ 1 + φ₂ W := fun W hW => by simpa using hfun 1 h1 W hW
  have e0 := e1 1 h1
  have hg : ∀ x ∈ I, ∀ y ∈ I, φ (x * y) - φ 1 = (φ x - φ 1) + (φ y - φ 1) := by
    intro x hx y hy
    linarith [hfun x hx y hy, e1 x hx, e2 y hy]
  obtain ⟨C, hC, hlog⟩ := log_of_mul_of_monotoneOn (g := fun W => φ W - φ 1)
    (fun x hx y hy hxy => sub_le_sub_right (hmono (hsub hx) (hsub hy) hxy) _)
    (fun x hx y hy => hg x (hsub hx) y (hsub hy))
  have hall : ∀ W ∈ I, φ W - φ 1 = C * Real.log W := by
    intro W hW
    by_cases hW1 : W ≤ 1
    · exact hlog W ⟨hpos W hW, hW1⟩
    · have hWpos := hpos W hW
      have hinv : W⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hWpos, inv_le_one_of_one_le₀ (not_le.mp hW1).le⟩
      have h2 := hg W hW W⁻¹ (hsub hinv)
      have h3 := hlog W⁻¹ hinv
      simp only [Real.log_inv] at h3
      rw [mul_inv_cancel₀ hWpos.ne'] at h2
      linarith
  refine ⟨C, φ₁ 1, φ₂ 1, hC, fun W hW => ⟨?_, ?_, ?_⟩, fun W₀ hW₀ W hW => ?_⟩
  · linarith [hall W hW, e1 W hW]
  · linarith [hall W hW, e2 W hW]
  · linarith [hall W hW]
  · rw [Real.log_div (hpos W hW).ne' (hpos W₀ hW₀).ne']
    linarith [hall W hW, hall W₀ hW₀]

/-- Control: without the monotonicity the conclusion fails. -/
theorem boltzmann_needs_monotone : ∃ φ : ℝ → ℝ, (∀ W₁ ∈ Set.Ioi (0 : ℝ), ∀ W₂ ∈ Set.Ioi (0 : ℝ), φ (W₁ * W₂) = φ W₁ + φ W₂) ∧
    ¬ ∃ C c : ℝ, ∀ W ∈ Set.Ioi (0 : ℝ), φ W = C * Real.log W + c := by
  have hlt : Submodule.span ℚ {(1 : ℝ)} < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    have hm : Real.sqrt 2 ∈ Submodule.span ℚ {(1 : ℝ)} := h ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hm
    exact irrational_sqrt_two ⟨q, by rw [← hq, Rat.smul_def, mul_one]⟩
  obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hf1 : f 1 = 0 := hker (Submodule.mem_span_singleton_self 1)
  refine ⟨fun W => (f (Real.log W) : ℝ), ?_, ?_⟩
  · intro W₁ h₁ W₂ h₂
    simp only [Set.mem_Ioi] at h₁ h₂
    show (f (Real.log (W₁ * W₂)) : ℝ) = f (Real.log W₁) + f (Real.log W₂)
    rw [Real.log_mul h₁.ne' h₂.ne', map_add, Rat.cast_add]
  · rintro ⟨C, c, h⟩
    apply hf0
    have hx (x : ℝ) : (f x : ℝ) = C * x + c := by
      simpa using h (Real.exp x) (Real.exp_pos x)
    have hc : c = 0 := by simpa using (hx 0).symm
    have hC : C = 0 := by simpa [hf1, hc] using (hx 1).symm
    ext x
    have := hx x
    rw [hC, hc, zero_mul, zero_add] at this
    exact_mod_cast this

end Einstein1905.Lichtquanten
