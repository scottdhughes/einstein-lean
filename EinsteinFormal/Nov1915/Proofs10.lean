import EinsteinFormal.Nov1915.Statements10

/-!
# Proofs of the statements for *Erklärung der Perihelbewegung des Merkur* (18 November 1915), pp. 838–839

Proves `EinsteinFormal.Nov1915.Statements10`:
* the first display of p. 838: change of variables x = X(φ) on (φ₁, φ₂), whose image is (α₁, α₂) by strict
  monotonicity and the intermediate value theorem; there |X′| = √P(X), so |X′| · 1/√P(X) = 1
  (`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`);
* the two elementary integrals: d/dx arcsin((x − m)/h) = 1/√q with m, h the midpoint and half-width; x/√q is m/√q plus
  an odd function about m;
* the factorization: P minus the factored form is affine in x and vanishes at α₁ ≠ α₂;
* the expansions: with s = √(1 − t), 1/s − 1 − t/2 = (s − 1)²(s + 2)/(2s); the prefactor step is the expansion at
  w = u/(1 − t), since √(1 − u − t) = √(1 − t) √(1 − w);
* the value of the integral: 1/√P = (1/√q)(1/√(1 − w)) with w = α(α₁ + α₂ + x) ∈ [u, 2u] on [α₁, α₂], bounded by the
  expansion and integrated (`eqPhi_of`); (12) substitutes α(α₁ + α₂) = 2α/(a(1 − e²)); (13) adds the two halves of the
  revolution; (14) is algebra (its witness outside Lean's junk cases is `eq14_satisfiable`).
-/

namespace Einstein1915.Nov18

/-! ## The first display of p. 838 and the two elementary integrals -/

theorem eqPhiInt : EqPhiInt := by
  open Set MeasureTheory in
  intro A B α α₁ α₂ φ₁ φ₂ X X' hφ hα hder hsq hpos hmono
  let g : ℝ → ℝ := fun x => 1 / Real.sqrt (P11 A B α x)
  have hcont : ContinuousOn X (Icc φ₁ φ₂) := by
    intro x hx
    exact (hder x hx).continuousAt.continuousWithinAt
  have hinj : InjOn X (Ioo φ₁ φ₂) := by
    rcases hmono with ⟨hm, _, _⟩ | ⟨hm, _, _⟩
    · exact hm.injOn.mono Ioo_subset_Icc_self
    · exact hm.injOn.mono Ioo_subset_Icc_self
  have himage : X '' Ioo φ₁ φ₂ = Ioo α₁ α₂ := by
    rcases hmono with ⟨hm, hleft, hright⟩ | ⟨hm, hleft, hright⟩
    · simpa only [hleft, hright] using
        hcont.image_Ioo_of_strictMonoOn hφ.le hm
    · simpa only [hleft, hright] using
        hcont.image_Ioo_of_strictAntiOn hφ.le hm
  have hwithin : ∀ x ∈ Ioo φ₁ φ₂, HasDerivWithinAt X (X' x) (Ioo φ₁ φ₂) x := by
    intro x hx
    exact (hder x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  have hpoint : EqOn (fun x => |X' x| • g (X x)) (fun _ => (1 : ℝ))
      (Ioo φ₁ φ₂) := by
    intro x hx
    have hximage : X x ∈ Ioo α₁ α₂ := by
      rw [← himage]
      exact ⟨x, hx, rfl⟩
    have hp : 0 < P11 A B α (X x) := hpos (X x) hximage.1 hximage.2
    have hs : Real.sqrt (P11 A B α (X x)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hp)
    have habs : |X' x| = Real.sqrt (P11 A B α (X x)) := by
      simpa only [Real.sqrt_sq_eq_abs] using
        congrArg Real.sqrt (hsq x (Ioo_subset_Icc_self hx))
    simp [g, smul_eq_mul, habs, hs]
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo φ₁ φ₂) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have htrans : IntegrableOn (fun x => |X' x| • g (X x)) (Ioo φ₁ φ₂) :=
    hconst.congr_fun hpoint.symm measurableSet_Ioo
  have hint : IntegrableOn g (Ioo α₁ α₂) := by
    rw [← himage]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hwithin hinj g).2 htrans
  have hvalue : (∫ x in Ioo α₁ α₂, g x) = φ₂ - φ₁ := by
    rw [← himage,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hwithin hinj g,
      setIntegral_congr_fun measurableSet_Ioo hpoint]
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hφ.le]
    simp
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hα.le).2 hint
  · change φ₂ - φ₁ = ∫ x in α₁..α₂, g x
    rw [intervalIntegral.integral_of_le hα.le, integral_Ioc_eq_integral_Ioo]
    exact hvalue.symm

theorem eqIntegrals : EqIntegrals := by
  intro a b hab
  let m : ℝ := (a + b) / 2
  let h : ℝ := (b - a) / 2
  let q : ℝ → ℝ := fun x => -((x - a) * (x - b))
  let z : ℝ → ℝ := fun x => (x - m) / h
  let F : ℝ → ℝ := fun x => Real.arcsin (z x)
  have hh : 0 < h := by dsimp [h]; linarith
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hma : a - m = -h := by dsimp [m, h]; ring
  have hmb : b - m = h := by dsimp [m, h]; ring
  have hq (x : ℝ) : q x = h ^ 2 - (x - m) ^ 2 := by
    dsimp [q, h, m]
    ring
  have hzq (x : ℝ) : h ^ 2 * (1 - z x ^ 2) = q x := by
    rw [hq x]
    dsimp [z]
    field_simp
  have hsqrt (x : ℝ) : Real.sqrt (q x) = h * Real.sqrt (1 - z x ^ 2) := by
    rw [← hzq x, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq_eq_abs, abs_of_pos hh]
  have hFcont : ContinuousOn F (Set.Icc a b) := by
    dsimp [F, z]
    fun_prop
  have hFderiv (x : ℝ) (hx : x ∈ Set.Ioo a b) :
      HasDerivAt F (1 / Real.sqrt (q x)) x := by
    have hzl : -h < x - m := by rw [← hma]; linarith [hx.1]
    have hzr : x - m < h := by rw [← hmb]; linarith [hx.2]
    have hzlo : -1 < z x := by
      change -1 < (x - m) / h
      apply (lt_div_iff₀ hh).2
      nlinarith [hzl]
    have hzhi : z x < 1 := by
      change (x - m) / h < 1
      apply (div_lt_iff₀ hh).2
      nlinarith [hzr]
    have hzderiv : HasDerivAt z (1 / h) x := by
      have hd : HasDerivAt (fun y : ℝ => y - m) (1 - 0) x :=
        (hasDerivAt_id x).sub (hasDerivAt_const x m)
      simpa only [sub_zero] using hd.div_const h
    have hd := (Real.hasDerivAt_arcsin (ne_of_gt hzlo) (ne_of_lt hzhi)).comp x hzderiv
    change HasDerivAt F ((1 / Real.sqrt (1 - z x ^ 2)) * (1 / h)) x at hd
    convert hd using 1
    rw [hsqrt x]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hfint : IntervalIntegrable (fun x => 1 / Real.sqrt (q x))
      MeasureTheory.volume a b := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (g := F) (g' := fun x => 1 / Real.sqrt (q x))
    · simpa [Set.uIcc_of_le hab.le] using hFcont
    · simpa [min_eq_left hab.le, max_eq_right hab.le] using hFderiv
    · intro x hx
      positivity
  have hfirst : (∫ x in a..b, 1 / Real.sqrt (q x)) = Real.pi := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hFcont hFderiv hfint]
    have hza : z a = -1 := by
      change (a - m) / h = -1
      rw [hma]
      field_simp
    have hzb : z b = 1 := by
      change (b - m) / h = 1
      rw [hmb]
      field_simp
    simp [F, hza, hzb, Real.arcsin_one]
  let w : ℝ → ℝ := fun x => (x - m) / Real.sqrt (q x)
  have hwint : IntervalIntegrable w MeasureTheory.volume a b := by
    have hc : ContinuousOn (fun x : ℝ => x - m) (Set.uIcc a b) := by fun_prop
    simpa only [w, div_eq_mul_inv, one_mul] using hfint.continuousOn_mul hc
  have hxint : IntervalIntegrable (fun x => x / Real.sqrt (q x))
      MeasureTheory.volume a b := by
    have hc : ContinuousOn (fun x : ℝ => x) (Set.uIcc a b) := by fun_prop
    simpa only [div_eq_mul_inv, one_mul] using hfint.continuousOn_mul hc
  have hqrefl (x : ℝ) : q (a + b - x) = q x := by
    dsimp [q]
    ring
  have hwrefl (x : ℝ) : w (a + b - x) = -w x := by
    change (a + b - x - m) / Real.sqrt (q (a + b - x)) =
      -((x - m) / Real.sqrt (q x))
    rw [hqrefl]
    have he : a + b - x - m = -(x - m) := by dsimp [m]; ring
    rw [he, neg_div]
  have hwzero : (∫ x in a..b, w x) = 0 := by
    have hr : (∫ x in a..b, w (a + b - x)) = (∫ x in a..b, w x) := by
      convert intervalIntegral.integral_comp_sub_left (f := w) (a := a) (b := b)
        (a + b) using 1
      ring_nf
    simp_rw [hwrefl] at hr
    simp only [intervalIntegral.integral_neg] at hr
    linarith
  have hdecomp (x : ℝ) : x / Real.sqrt (q x) =
      m * (1 / Real.sqrt (q x)) + w x := by
    dsimp [w]
    ring
  have hsecond : (∫ x in a..b, x / Real.sqrt (q x)) =
      Real.pi * (a + b) / 2 := by
    calc
      _ = ∫ x in a..b, m * (1 / Real.sqrt (q x)) + w x := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hdecomp x
      _ = m * (∫ x in a..b, 1 / Real.sqrt (q x)) +
          (∫ x in a..b, w x) := by
        rw [intervalIntegral.integral_add (hfint.const_mul m) hwint]
        rw [intervalIntegral.integral_const_mul]
      _ = Real.pi * (a + b) / 2 := by
        rw [hfirst, hwzero]
        dsimp [m]
        ring
  exact ⟨by simpa [q] using hfint, by simpa [q] using hxint,
    by simpa [q] using hfirst, by simpa [q] using hsecond⟩

/-! ## The factorization and the two expansions -/

theorem eqFactor : EqFactor := by
  intro A B α α₁ α₂ hne h1 h2
  have hsub : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
  have hc : α / B ^ 2 = (α₁ + α₂) - α * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2) := by
    apply mul_left_cancel₀ hsub
    unfold P11 at h1 h2
    linear_combination h1 - h2
  have hfac : ∀ x, P11 A B α x = -((x - α₁) * (x - α₂)) * (1 - α * (α₁ + α₂) - α * x) := by
    intro x
    unfold P11 at h1 ⊢
    linear_combination h1 + (x - α₁) * hc
  refine ⟨hfac, ?_, ?_⟩
  · intro hα
    have h3 : 1 - α * (α₁ + α₂) - α * (1 / α - α₁ - α₂) = 0 := by
      rw [mul_sub, mul_sub, mul_one_div_cancel hα]
      ring
    rw [hfac, h3, mul_zero]
  · intro hα h0 hlt hu
    have hαα₁ : 0 ≤ α * α₁ := mul_nonneg hα.le h0
    refine ⟨?_, ?_⟩
    · have key : α₁ + 2 * α₂ < 1 / α := by
        rw [lt_div_iff₀ hα]
        nlinarith
      linarith
    · intro x hx1 hx2
      rw [hfac]
      apply mul_pos
      · have := mul_neg_of_pos_of_neg (sub_pos.2 hx1) (sub_neg.2 hx2)
        linarith
      · have := mul_lt_mul_of_pos_left hx2 hα
        nlinarith

/-- The expansion of (1 − t)^{−1/2}, both sides, for 0 ≤ t ≤ ½. -/
theorem expand_inv_sqrt (t : ℝ) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 ≤ 1 / Real.sqrt (1 - t) - (1 + t / 2) ∧ 1 / Real.sqrt (1 - t) - (1 + t / 2) ≤ t ^ 2 := by
  have h1t : 0 < 1 - t := by linarith
  obtain ⟨s, hs0, hs⟩ : ∃ s, 0 < s ∧ Real.sqrt (1 - t) = s := ⟨_, Real.sqrt_pos.2 h1t, rfl⟩
  have hss : s ^ 2 = 1 - t := by rw [← hs]; exact Real.sq_sqrt h1t.le
  have ht : t = 1 - s ^ 2 := by linarith
  have hs2 : 1 / 2 ≤ s ^ 2 := by linarith
  rw [hs, ht]
  constructor
  · rw [sub_nonneg, le_div_iff₀ hs0]
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (by linarith : (0 : ℝ) ≤ s + 2)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hs0]
    have hk : 0 ≤ (1 + s) ^ 2 * s - (s + 2) / 2 := by nlinarith [pow_pos hs0 3]
    nlinarith [mul_nonneg (sq_nonneg (1 - s)) hk]

theorem eqExpand : EqExpand := by
  refine ⟨?_, expand_inv_sqrt⟩
  intro u t ht0 htu hu
  have h1t : 0 < 1 - t := by linarith
  set w := u / (1 - t) with hw
  have hwt : w * (1 - t) = u := by rw [hw]; field_simp
  have hu0 : 0 ≤ u := le_trans ht0 htu
  have hw0 : u ≤ w := by rw [hw, le_div_iff₀ h1t]; nlinarith
  have hw1 : w ≤ 4 / 3 * u := by
    rw [hw, div_le_iff₀ h1t]; nlinarith
  obtain ⟨hlo, hhi⟩ := expand_inv_sqrt w (by linarith) (by linarith)
  obtain ⟨r, hr0, hr⟩ : ∃ r, 0 < r ∧ Real.sqrt (1 - t) = r := ⟨_, Real.sqrt_pos.2 h1t, rfl⟩
  have hrr : r ^ 2 = 1 - t := by rw [← hr]; exact Real.sq_sqrt h1t.le
  have h1w : 0 < 1 - w := by linarith
  obtain ⟨v, hv0, hv⟩ : ∃ v, 0 < v ∧ Real.sqrt (1 - w) = v := ⟨_, Real.sqrt_pos.2 h1w, rfl⟩
  have hρ : Real.sqrt (1 - u - t) = r * v := by
    rw [← hr, ← hv, ← Real.sqrt_mul h1t.le]
    congr 1
    linear_combination hwt
  rw [hρ, hr]
  rw [hv] at hlo hhi
  have hD : 1 / (r * v) - (1 + u / 2) / r = (1 / r) * (1 / v - 1 - u / 2) := by
    field_simp
    ring
  rw [hD]
  have hr1 : 22 / 27 ≤ r := by nlinarith
  have hE : 1 / v - 1 - u / 2 ≤ 22 / 9 * u ^ 2 := by
    have : w - u = w * t := by linear_combination hwt
    nlinarith [mul_le_mul_of_nonneg_left (le_trans htu (le_refl u)) (by linarith : (0 : ℝ) ≤ w)]
  have hE0 : 0 ≤ 1 / v - 1 - u / 2 := by linarith
  constructor
  · exact mul_nonneg (by positivity) hE0
  · rw [show 1 / r * (1 / v - 1 - u / 2) = (1 / v - 1 - u / 2) / r by ring, div_le_iff₀ hr0]
    nlinarith [mul_le_mul_of_nonneg_left hr1 (sq_nonneg u)]

/-! ## The value of the integral, (12), (13) and (14) -/

/-- `EqPhi` from the integrals, the factorization and the expansion. -/
theorem eqPhi_of (hI : EqIntegrals) (hF : EqFactor) (hE : EqExpand) : EqPhi := by
  intro A B α α₁ α₂ hα hα₁ h₁₂ hroot₁ hroot₂ hu
  let u : ℝ := α * (α₁ + α₂)
  let q : ℝ → ℝ := fun x => -((x - α₁) * (x - α₂))
  let w : ℝ → ℝ := fun x => u + α * x
  let k : ℝ → ℝ := fun x => 1 / Real.sqrt (q x)
  let lower : ℝ → ℝ := fun x => (1 + u / 2) * k x + (α / 2) * (x / Real.sqrt (q x))
  let error : ℝ → ℝ := fun x => (4 * u ^ 2) * k x
  have hfactor := (hF A B α α₁ α₂ (ne_of_lt h₁₂) hroot₁ hroot₂).1
  have hp (x : ℝ) : P11 A B α x = q x * (1 - w x) := by
    dsimp [q, w, u]
    rw [hfactor x]
    ring
  have hq (x : ℝ) (hx : x ∈ Set.Icc α₁ α₂) : 0 ≤ q x := by
    dsimp [q]
    exact neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2))
  have hsmall (x : ℝ) (hx : x ∈ Set.Icc α₁ α₂) :
      0 ≤ w x ∧ w x ≤ 2 * u ∧ w x ≤ 1 / 2 := by
    have hx0 : 0 ≤ x := le_trans hα₁ hx.1
    have hmul₁ : 0 ≤ α * x := mul_nonneg hα.le hx0
    have hmul₂ : 0 ≤ α * (α₁ + α₂ - x) :=
      mul_nonneg hα.le (by linarith [hx.2])
    have hu0 : 0 ≤ u := mul_nonneg hα.le (by linarith [hα₁, h₁₂])
    dsimp [w, u] at *
    constructor
    · nlinarith
    constructor
    · nlinarith
    · nlinarith
  have hpos (x : ℝ) (hx : x ∈ Set.Icc α₁ α₂) : 0 < 1 - w x := by
    linarith [(hsmall x hx).2.2]
  have hsplit (x : ℝ) (hx : x ∈ Set.Icc α₁ α₂) :
      1 / Real.sqrt (P11 A B α x) = k x * (1 / Real.sqrt (1 - w x)) := by
    rw [hp x, Real.sqrt_mul (hq x hx)]
    simp only [k, one_div, mul_inv_rev]
    ring
  have hcont : ContinuousOn (fun x : ℝ => 1 / Real.sqrt (1 - w x))
      (Set.uIcc α₁ α₂) := by
    rw [Set.uIcc_of_le h₁₂.le]
    apply ContinuousOn.div (by fun_prop) (by dsimp [w, u]; fun_prop)
    intro x hx
    exact (Real.sqrt_pos.2 (hpos x hx)).ne'
  obtain ⟨hk, hxk, hkval, hxkval⟩ := hI α₁ α₂ h₁₂
  have hk' : IntervalIntegrable k MeasureTheory.volume α₁ α₂ := by
    simpa only [k, q] using hk
  have hxk' : IntervalIntegrable (fun x => x / Real.sqrt (q x))
      MeasureTheory.volume α₁ α₂ := by
    simpa only [q] using hxk
  have hprod : IntervalIntegrable
      (fun x => (1 / Real.sqrt (1 - w x)) * k x)
      MeasureTheory.volume α₁ α₂ := hk'.continuousOn_mul hcont
  have hmain : IntervalIntegrable (fun x => 1 / Real.sqrt (P11 A B α x))
      MeasureTheory.volume α₁ α₂ := by
    apply hprod.congr
    intro x hx
    calc
      (1 / Real.sqrt (1 - w x)) * k x =
          k x * (1 / Real.sqrt (1 - w x)) := mul_comm _ _
      _ = 1 / Real.sqrt (P11 A B α x) :=
        (hsplit x (Set.Ioc_subset_Icc_self (Set.uIoc_of_le h₁₂.le ▸ hx))).symm
  have hlower : IntervalIntegrable lower MeasureTheory.volume α₁ α₂ := by
    exact (hk'.const_mul (1 + u / 2)).add (hxk'.const_mul (α / 2))
  have herror : IntervalIntegrable error MeasureTheory.volume α₁ α₂ :=
    hk'.const_mul (4 * u ^ 2)
  have hbound (x : ℝ) (hx : x ∈ Set.Icc α₁ α₂) :
      lower x ≤ 1 / Real.sqrt (P11 A B α x) ∧
      1 / Real.sqrt (P11 A B α x) ≤ lower x + error x := by
    obtain ⟨hw0, hw2u, hw12⟩ := hsmall x hx
    obtain ⟨hlo, hhi⟩ := hE.2 (w x) hw0 hw12
    have hu0 : 0 ≤ u := mul_nonneg hα.le (by linarith [hα₁, h₁₂])
    have hsq : (w x) ^ 2 ≤ 4 * u ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * u - w x)
        (by linarith : 0 ≤ 2 * u + w x)]
    have hk0 : 0 ≤ k x := by dsimp [k]; positivity
    have hlid : lower x = k x * (1 + w x / 2) := by
      dsimp [lower, k, w]
      simp only [div_eq_mul_inv, one_mul]
      ring
    have huid : lower x + error x = k x * (1 + w x / 2 + 4 * u ^ 2) := by
      dsimp [lower, error, k, w]
      simp only [div_eq_mul_inv, one_mul]
      ring
    constructor
    · rw [hlid, hsplit x hx]
      exact mul_le_mul_of_nonneg_left (by linarith) hk0
    · rw [huid, hsplit x hx]
      exact mul_le_mul_of_nonneg_left (by linarith) hk0
  have hlval : (∫ x in α₁..α₂, lower x) = Real.pi * (1 + 3 / 4 * u) := by
    dsimp [lower]
    rw [intervalIntegral.integral_add (hk'.const_mul (1 + u / 2))
      (hxk'.const_mul (α / 2))]
    simp only [intervalIntegral.integral_const_mul]
    rw [show (∫ x in α₁..α₂, k x) = Real.pi by simpa only [k, q] using hkval,
      show (∫ x in α₁..α₂, x / Real.sqrt (q x)) =
        Real.pi * (α₁ + α₂) / 2 by simpa only [q] using hxkval]
    dsimp [u]
    ring
  have herrval : (∫ x in α₁..α₂, error x) = 4 * Real.pi * u ^ 2 := by
    dsimp [error]
    rw [intervalIntegral.integral_const_mul]
    rw [show (∫ x in α₁..α₂, k x) = Real.pi by simpa only [k, q] using hkval]
    ring
  refine ⟨hmain, ?_, ?_⟩
  · calc
      Real.pi * (1 + 3 / 4 * (α * (α₁ + α₂))) = ∫ x in α₁..α₂, lower x := by
        simpa only [u] using hlval.symm
      _ ≤ ∫ x in α₁..α₂, 1 / Real.sqrt (P11 A B α x) :=
        intervalIntegral.integral_mono_on h₁₂.le hlower hmain (fun x hx => (hbound x hx).1)
  · calc
      (∫ x in α₁..α₂, 1 / Real.sqrt (P11 A B α x)) ≤
          ∫ x in α₁..α₂, lower x + error x :=
        intervalIntegral.integral_mono_on h₁₂.le hmain (hlower.add herror)
          (fun x hx => (hbound x hx).2)
      _ = Real.pi * (1 + 3 / 4 * (α * (α₁ + α₂))) +
          4 * Real.pi * (α * (α₁ + α₂)) ^ 2 := by
        rw [intervalIntegral.integral_add hlower herror, hlval, herrval]

theorem eqPhi : EqPhi := eqPhi_of eqIntegrals eqFactor eqExpand

/-- (12) from the value of the integral. -/
theorem eq12_of (hP : EqPhi) : Eq12 := by
  intro A B α a e hα ha he0 he1 h1 h2 hk
  have hp : 0 < a * (1 + e) := by positivity
  have hm : 0 < a * (1 - e) := mul_pos ha (by linarith)
  have hlt : 1 / (a * (1 + e)) < 1 / (a * (1 - e)) :=
    one_div_lt_one_div_of_lt hm (by nlinarith)
  have hsum : α * (1 / (a * (1 + e)) + 1 / (a * (1 - e))) = 2 * (α / (a * (1 - e ^ 2))) := by
    have h1e : (1 - e ^ 2) ≠ 0 := by nlinarith
    field_simp
    ring
  obtain ⟨-, hlo, hhi⟩ := hP A B α _ _ hα (by positivity) hlt h1 h2 (by rw [hsum]; linarith)
  rw [hsum] at hlo hhi
  constructor
  · linarith
  · nlinarith

theorem eq12 : Eq12 := eq12_of eqPhi

/-- (13) from the first display (twice), the factorization and (12). -/
theorem eq13_of (hI : EqPhiInt) (hF : EqFactor) (h12 : Eq12) : Eq13 := by
  intro A B α a e φ₀ φ₁ φ₂ X X' hα ha he0 he1 h1 h2 hk h01 h12' hd hX hanti hmono hX0 hX1 hX2
  have hm : 0 < a * (1 - e) := mul_pos ha (by linarith)
  have hlt : 1 / (a * (1 + e)) < 1 / (a * (1 - e)) :=
    one_div_lt_one_div_of_lt hm (by nlinarith)
  have hsum : α * (1 / (a * (1 + e)) + 1 / (a * (1 - e))) = 2 * (α / (a * (1 - e ^ 2))) := by
    have h1e : (1 - e ^ 2) ≠ 0 := by nlinarith
    have : (1 - e) ≠ 0 := by linarith
    have : (1 + e) ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨-, -, hpos⟩ := hF A B α _ _ hlt.ne h1 h2
  have hpos' := (hpos hα (by positivity) hlt (by rw [hsum]; linarith)).2
  have hsub1 : Set.Icc φ₀ φ₁ ⊆ Set.Icc φ₀ φ₂ := Set.Icc_subset_Icc_right h12'.le
  have hsub2 : Set.Icc φ₁ φ₂ ⊆ Set.Icc φ₀ φ₂ := Set.Icc_subset_Icc_left h01.le
  obtain ⟨-, hI1⟩ := hI A B α _ _ φ₀ φ₁ X X' h01 hlt (fun φ hφ => hd φ (hsub1 hφ))
    (fun φ hφ => hX φ (hsub1 hφ)) hpos' (Or.inr ⟨hanti, hX0, hX1⟩)
  obtain ⟨-, hI2⟩ := hI A B α _ _ φ₁ φ₂ X X' h12' hlt (fun φ hφ => hd φ (hsub2 hφ))
    (fun φ hφ => hX φ (hsub2 hφ)) hpos' (Or.inl ⟨hmono, hX1, hX2⟩)
  obtain ⟨hlo, hhi⟩ := h12 A B α a e hα ha he0 he1 h1 h2 hk
  constructor <;> nlinarith

theorem eq13 : Eq13 := eq13_of eqPhiInt eqFactor eq12

theorem eq14 : Eq14 := by
  intro α a e T c h
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hα : α = 2 * (a ^ 3 * (2 * Real.pi / (c * T)) ^ 2) := by linarith
    subst hα
    rw [div_pow, mul_pow]
    field_simp
    ring

/-! ## The hypotheses on the roots are satisfiable -/

/-- The hypotheses of `EqPhi` on the roots are satisfiable. -/
theorem eqPhi_satisfiable : ∃ A B α α₁ α₂ : ℝ, 0 < α ∧ 0 ≤ α₁ ∧ α₁ < α₂ ∧ P11 A B α α₁ = 0 ∧
    P11 A B α α₂ = 0 ∧ α * (α₁ + α₂) ≤ 1 / 4 :=
  ⟨-17 / 774, 1 / 6, 3 / 43, 1, 2, by norm_num, by norm_num, by norm_num, by unfold P11; norm_num,
    by unfold P11; norm_num, by norm_num⟩

/-- The hypotheses of `Eq12` on the roots are satisfiable: a = 3/4, e = 1/3 give the roots 1 and 2. -/
theorem eq12_satisfiable : ∃ A B α a e : ℝ, 0 < α ∧ 0 < a ∧ 0 < e ∧ e < 1 ∧
    P11 A B α (1 / (a * (1 + e))) = 0 ∧ P11 A B α (1 / (a * (1 - e))) = 0 ∧ α / (a * (1 - e ^ 2)) ≤ 1 / 8 :=
  ⟨-17 / 774, 1 / 6, 3 / 43, 3 / 4, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
    by unfold P11; norm_num, by unfold P11; norm_num, by norm_num⟩


/-- The integral of (12) converges under the hypotheses of `Eq12`. `Eq12` does not assert this convergence (the header
of `Statements10.lean` notes it); its lower bound carries it: a non-integrable integrand has integral 0 in Lean, below
π(1 + (3/2)k) > 0. -/
theorem eq12_integrable (A B α a e : ℝ) (hα : 0 < α) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1)
    (h1 : P11 A B α (1 / (a * (1 + e))) = 0) (h2 : P11 A B α (1 / (a * (1 - e))) = 0)
    (hk : α / (a * (1 - e ^ 2)) ≤ 1 / 8) :
    IntervalIntegrable (fun x => 1 / Real.sqrt (P11 A B α x)) MeasureTheory.volume
      (1 / (a * (1 + e))) (1 / (a * (1 - e))) := by
  by_contra hni
  have h := (eq12 A B α a e hα ha he0 he1 h1 h2 hk).1
  rw [intervalIntegral.integral_undef hni] at h
  have hk0 : 0 < α / (a * (1 - e ^ 2)) := div_pos hα (mul_pos ha (by nlinarith))
  nlinarith [Real.pi_pos, mul_pos Real.pi_pos hk0]

/-- The hypothesis of `Eq14` is satisfiable outside Lean's junk cases: a = 1, c = 1, T = 2π give a³(2π/(cT))² = 1 = α/2
for α = 2, with a, T, c and 1 − e² nonzero (e = 0); there both sides of (14) are 6π. -/
theorem eq14_satisfiable : ∃ α a e T c : ℝ, a ^ 3 * (2 * Real.pi / (c * T)) ^ 2 = α / 2 ∧
    a ≠ 0 ∧ T ≠ 0 ∧ c ≠ 0 ∧ 1 - e ^ 2 ≠ 0 ∧
    3 * Real.pi * (α / (a * (1 - e ^ 2))) = 6 * Real.pi ∧
    24 * Real.pi ^ 3 * a ^ 2 / (T ^ 2 * c ^ 2 * (1 - e ^ 2)) = 6 * Real.pi := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨2, 1, 0, 2 * Real.pi, 1, ?_, one_ne_zero, by positivity, one_ne_zero, by norm_num, by ring, ?_⟩
  · field_simp
  · field_simp
    ring

example : True := by
  obtain ⟨α, a, e, T, c, h, -, -, -, -, -, -⟩ := eq14_satisfiable
  have _ := eq14 α a e T c h
  trivial

/-! ## The printed prefactor is false -/

/-- With the printed prefactor [1 + α(α₁ + α₂)], the third display of p. 838 is not within 3u², even in absolute value:
at u = 1/100, t = 0, 1/√(99/100) − 101/100 < −3/10⁴. -/
theorem prefactor_printed_false : ¬ ∀ u t : ℝ, 0 ≤ t → t ≤ u → u ≤ 1 / 4 →
    |1 / Real.sqrt (1 - u - t) - (1 + u) / Real.sqrt (1 - t)| ≤ 3 * u ^ 2 := by
  intro h
  have h0 := h (1 / 100) 0 le_rfl (by norm_num) (by norm_num)
  have e1 : (1 : ℝ) - 1 / 100 - 0 = 99 / 100 := by norm_num
  have e2 : Real.sqrt (1 - 0) = 1 := by simp
  rw [e1, e2, div_one] at h0
  have hs : (9949 / 10000 : ℝ) < Real.sqrt (99 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt (99 / 100) := by linarith
  have hlt : 1 / Real.sqrt (99 / 100) < 10096 / 10000 := by
    rw [div_lt_iff₀ hpos]; nlinarith
  have key : (1 : ℝ) + 1 / 100 - 3 * (1 / 100) ^ 2 = 10097 / 10000 := by norm_num
  linarith [(abs_le.1 h0).1]

/-- The result the printed prefactor gives, π[1 + (5/4)α(α₁ + α₂)], is false as a lower bound for the integral: for A =
−79/7128, B = 1/9, α = 3/88 the roots are 1 and 2, u = 9/88 < ⅛, and `eqPhi` bounds the integral by π(1 + ¾u) + 4πu² <
π(1 + (5/4)u). -/
theorem phi_printed_false : ¬ ∀ (A B α α₁ α₂ : ℝ), 0 < α → 0 ≤ α₁ → α₁ < α₂ → P11 A B α α₁ = 0 →
    P11 A B α α₂ = 0 → α * (α₁ + α₂) ≤ 1 / 4 →
    Real.pi * (1 + 5 / 4 * (α * (α₁ + α₂))) ≤ ∫ x in α₁..α₂, 1 / Real.sqrt (P11 A B α x) := by
  intro h
  have hP1 : P11 (-79 / 7128) (1 / 9) (3 / 88) 1 = 0 := by unfold P11; norm_num
  have hP2 : P11 (-79 / 7128) (1 / 9) (3 / 88) 2 = 0 := by unfold P11; norm_num
  have h1 := h _ _ _ 1 2 (by norm_num) (by norm_num) (by norm_num) hP1 hP2 (by norm_num)
  have h2 := (eqPhi _ _ _ 1 2 (by norm_num) (by norm_num) (by norm_num) hP1 hP2 (by norm_num)).2.2
  nlinarith [Real.pi_pos]

end Einstein1915.Nov18
