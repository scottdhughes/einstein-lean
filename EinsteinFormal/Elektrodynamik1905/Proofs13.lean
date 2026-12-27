import EinsteinFormal.Elektrodynamik1905.Statements13
import EinsteinFormal.Elektrodynamik1905.Proofs12

/-!
# Proofs of the statements for §§ 4–5 of *Zur Elektrodynamik bewegter Körper* (1905)

Proves `EinsteinFormal.Elektrodynamik1905.Statements13`:
* p. 903: at t = 0 the components of `lorentz V v` are βx, y, z, and (βx)² = x²/(√(1 − (v/V)²))²; the standard
  form of the ellipsoid is the same equation divided by R²; the body at rest in K seen from k is the same with −v
  (`beta_neg`);
* p. 904: τ at x = vt is t(1 − (v/V)²)/√(1 − (v/V)²) = t√(1 − (v/V)²) (`Real.div_sqrt`); the lag's bounds are two
  polynomial inequalities in u = (v/V)² and r = √(1 − u), (1 − u/2 − u²/8)² − (1 − u) = u⁴/64 + u³/8 ≥ 0 and
  (1 − u) − (1 − u/2 − u²/2)² = u²(1 − u)(u + 3)/4 ≥ 0, each turned into a bound on r;
* p. 905: the three lines in k and in K are equivalent by clearing β > 0 and 1 + vw_ξ/V²; dx/dt, dy/dt by
  `deriv_const_mul_field`; the angle by `Real.cos_arctan`, `Real.sin_arctan`;
* p. 906: (velX² + velY²)(1 + vw cos α/V²)² = (v² + w² + 2vw cos α) − (vw sin α/V)² by sin² + cos² = 1, then roots;
  the collinear, ϰ–λ and light-speed displays are quotients cleared with their positive denominators;
* pp. 906–907: β(u) = β(v)β(w)(1 + vw/V²) for u = (v + w)/(1 + vw/V²) (`beta_addVel`), then the four components;
  closure from V ∓ u = (V ∓ v)(V ∓ w)/(V(1 + vw/V²)); the identity from β(0) = 1.

Printed, not among the statements: `axis_zero_at_V` (p. 903, "Für v = V schrumpfen …", for the axis of the ellipsoid; leg 13b
has the limit for a body of any shape). Unprinted remarks: `arctg_needs_positive_wxi`, `addVel_assoc` (from the injectivity of
v ↦ `lorentz V v` and the associativity of composition), `addVel_symm`; `moved_clock_lower` (the lower bound ⅛ t (v/V)⁴ `Eq904Lag`
leaves out) and `lorentz_group` (closure, identity and inverse in one statement).
-/


namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-! ## pp. 903–904: the moving sphere and the lag of the moving clock -/

lemma sphere_radius_equiv (R x y z s : ℝ) (hR : R ≠ 0) (hs : s ≠ 0) :
    (x ^ 2 / s ^ 2 + y ^ 2 + z ^ 2 = R ^ 2 ↔
      x ^ 2 / (R * s) ^ 2 + y ^ 2 / R ^ 2 + z ^ 2 / R ^ 2 = 1) := by
  have hscale : x ^ 2 / (R * s) ^ 2 + y ^ 2 / R ^ 2 + z ^ 2 / R ^ 2 =
      (x ^ 2 / s ^ 2 + y ^ 2 + z ^ 2) / R ^ 2 := by
    field_simp
  rw [hscale, div_eq_iff (pow_ne_zero 2 hR), one_mul]

theorem eq903Sphere : Eq903Sphere := by
  intro V v R x y z hv
  have hs : Real.sqrt (1 - (v / V) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_sq_pos hv)).ne'
  have hβx : (beta V v * x) ^ 2 =
      x ^ 2 / (Real.sqrt (1 - (v / V) ^ 2)) ^ 2 := by
    unfold beta
    ring
  simp [lorentz, lorPhi, ev] at *
  constructor
  · rw [hβx]
  · intro hR
    exact sphere_radius_equiv R x y z _ hR.ne' hs

theorem eq903Rest : Eq903Rest := by
  intro V v R ξ η ζ hv
  have hβx : (beta V (-v) * ξ) ^ 2 =
      ξ ^ 2 / (Real.sqrt (1 - (v / V) ^ 2)) ^ 2 := by
    rw [beta_neg]
    unfold beta
    ring
  simp [lorentz, lorPhi, ev] at *
  rw [hβx]

theorem eq904Lag : Eq904Lag := by
  intro V v hv
  let u : ℝ := (v / V) ^ 2
  let r : ℝ := Real.sqrt (1 - u)
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u < 1 := by dsimp [u]; linarith [one_sub_sq_pos hv]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - u := Real.sq_sqrt (by linarith : 0 ≤ 1 - u)
  have hu2 : u ^ 2 ≤ u := by
    nlinarith [mul_nonneg hu0 (show 0 ≤ 1 - u by linarith)]
  have hA0 : 0 ≤ 1 - u / 2 - u ^ 2 / 8 := by nlinarith
  have hA2 : r ^ 2 ≤ (1 - u / 2 - u ^ 2 / 8) ^ 2 := by
    nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 4]
  have hrA : r ≤ 1 - u / 2 - u ^ 2 / 8 := by nlinarith
  have hB0 : 0 ≤ 1 - u / 2 - u ^ 2 / 2 := by nlinarith
  have hB2 : (1 - u / 2 - u ^ 2 / 2) ^ 2 ≤ r ^ 2 := by
    have hp : 0 ≤ u ^ 2 * (1 - u) * (u + 3) :=
      mul_nonneg (mul_nonneg (sq_nonneg u) (show 0 ≤ 1 - u by linarith)) (by linarith)
    nlinarith
  have hBr : 1 - u / 2 - u ^ 2 / 2 ≤ r := by nlinarith
  have hlow : u ^ 2 / 8 ≤ (1 - r) - 1 / 2 * u := by nlinarith
  have hhigh : (1 - r) - 1 / 2 * u ≤ u ^ 2 / 2 := by nlinarith
  have hpow : (v / V) ^ 4 = u ^ 2 := by dsimp [u]; ring
  have hlag (t : ℝ) :
      (t - t * Real.sqrt (1 - (v / V) ^ 2)) - 1 / 2 * t * v ^ 2 / V ^ 2 =
        t * ((1 - r) - 1 / 2 * u) := by
    dsimp [r, u]
    rw [div_pow]
    ring
  constructor
  · simpa [r, u, ← hpow] using hlow
  constructor
  · simpa [r, u, ← hpow] using hhigh
  · intro t ht
    rw [hlag, hpow]
    constructor
    · exact mul_nonneg ht (le_trans (by positivity) hlow)
    · nlinarith [mul_le_mul_of_nonneg_left hhigh ht]

/-! ## p. 904: the clock at the origin of k; p. 906: the collinear, ϰ–λ and light-speed displays; unprinted remarks -/

/-! ### p. 904: the clock at the origin of k -/

theorem eq904Clock : Eq904Clock := by
  intro V v x t hv
  have hs : 0 < 1 - (v / V) ^ 2 := one_sub_sq_pos hv
  have hV : 0 < V := V_pos_of_abs_lt hv
  have hτ : lorentz V v (ev x 0 0 t) 3 = 1 / Real.sqrt (1 - (v / V) ^ 2) * (t - v / V ^ 2 * x) := by
    simp [lorentz, lorPhi, ev, beta]
  refine ⟨hτ, fun hx => ⟨?_, by ring⟩⟩
  rw [hτ, hx, show t - v / V ^ 2 * (v * t) = t * (1 - (v / V) ^ 2) by field_simp,
    show 1 / Real.sqrt (1 - (v / V) ^ 2) * (t * (1 - (v / V) ^ 2))
      = t * ((1 - (v / V) ^ 2) / Real.sqrt (1 - (v / V) ^ 2)) by ring, Real.div_sqrt]

/-! ### p. 906: the collinear case, the ϰ–λ form, the light-speed case -/

theorem eq906Collinear : Eq906Collinear := by
  intro V v w hv hv0 hw0
  have hV : 0 < V := V_pos_of_abs_lt hv
  have hX : velX V v w = (v + w) / (1 + v * w / V ^ 2) := by unfold velX; ring
  have hY : velY V v w 0 = 0 := by simp [velY]
  have hpos : 0 ≤ (v + w) / (1 + v * w / V ^ 2) := by positivity
  refine ⟨?_, ?_, hX, hY, rfl⟩
  · unfold U
    rw [hX, hY]
    simpa using Real.sqrt_sq hpos
  · unfold Uprint
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    rw [show v ^ 2 + w ^ 2 + 2 * v * w = (v + w) ^ 2 by ring, Real.sqrt_sq (by linarith)]

theorem eq906Sub : Eq906Sub := by
  intro V κ μ hκ hκV hμ hμV
  have hV : 0 < V := by linarith
  have h1 : 0 < V - κ := by linarith
  have h2 : 0 < V - μ := by linarith
  have hprod : 0 < (V - κ) * (V - μ) / V := by positivity
  have hden : 0 < 2 * V - κ - μ + κ * μ / V := by
    have : 2 * V - κ - μ + κ * μ / V = V + (V - κ) * (V - μ) / V := by field_simp; ring
    rw [this]; linarith
  have hD : 0 < 1 + (V - κ) * (V - μ) / V ^ 2 := by
    have : 0 < (V - κ) * (V - μ) / V ^ 2 := by positivity
    linarith
  constructor
  · unfold addVel
    rw [div_eq_div_iff hD.ne' hden.ne']
    field_simp
    ring
  · rw [div_lt_iff₀ hden]
    have : V * (2 * V - κ - μ + κ * μ / V) = V * (2 * V - κ - μ) + κ * μ := by field_simp
    rw [this]
    have := mul_pos hκ hμ
    linarith

theorem eq906Light : Eq906Light := by
  intro V w hV hw
  have hw' : -V < w := (abs_lt.mp hw).1
  have hD : 1 + w / V ≠ 0 := by
    intro h
    have : w = -V := by field_simp at h; linarith
    linarith
  have h1 : V + w ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · unfold addVel
    rw [show V * w / V ^ 2 = w / V by field_simp]
  · intro v hv
    have hv' : -V < v := (abs_lt.mp hv).1
    have hD' : 1 + v * V / V ^ 2 ≠ 0 := by
      rw [show v * V / V ^ 2 = v / V by field_simp]
      intro h
      have : v = -V := by field_simp at h; linarith
      linarith
    unfold velX
    rw [div_eq_iff hD']
    field_simp

/-! ### Unprinted remarks -/

/-- p. 905's α = arctg(w_η/w_ξ) is the angle between v and w (w cos α = w_ξ) only for w_ξ > 0, the case stated in
`Eq905U`: for (w_ξ, w_η) = (−1, 0) the arctangent is 0 and w cos α = 1 ≠ w_ξ. -/
theorem arctg_needs_positive_wxi : ∃ wξ wη : ℝ, wξ < 0 ∧ wmag wξ wη * Real.cos (alpha wξ wη) ≠ wξ :=
  ⟨-1, 0, by norm_num, by norm_num [wmag, alpha]⟩

/-- p. 903, "Für v = V schrumpfen alle bewegten Objekte … in flächenhafte Gebilde zusammen": the axis R√(1 − (v/V)²)
of `Eq903Sphere` vanishes at v = V (V ≠ 0). -/
theorem axis_zero_at_V (V R : ℝ) (hV : V ≠ 0) : R * Real.sqrt (1 - (V / V) ^ 2) = 0 := by
  rw [div_self hV]; norm_num

/-- The collinear addition is symmetric in v and w, as the print remarks for the general U. -/
theorem addVel_symm (V v w : ℝ) : addVel V v w = addVel V w v := by
  unfold addVel; ring

/-! ## pp. 905–906: the motion of a point and the resultant velocity U -/

theorem eq905Motion : Eq905Motion := by
  intro V v wξ wη x y z t hv hd
  let a : ℝ := v / V ^ 2
  let d : ℝ := 1 + v * wξ / V ^ 2
  let s : ℝ := Real.sqrt (1 - (v / V) ^ 2)
  have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  have hβ : beta V v ≠ 0 := (beta_pos hv).ne'
  have hs : 0 < s := Real.sqrt_pos.mpr (one_sub_sq_pos hv)
  have hds : d = 1 + a * wξ := by dsimp [d, a]; ring
  have hs2 : s ^ 2 = 1 - v * a := by
    rw [Real.sq_sqrt (one_sub_sq_pos hv).le]
    dsimp [a]
    field_simp
  have hβs : beta V v * s = 1 := by
    change (1 / s) * s = 1
    field_simp
  have hfirst :
      (beta V v * (x - v * t) = wξ * (beta V v * (t - a * x))) ↔
        x = (wξ + v) / d * t := by
    have hfrac : (wξ + v) / d * t = ((wξ + v) * t) / d := by ring
    rw [hfrac, eq_div_iff hd]
    constructor
    · intro h
      have hh : x - v * t = wξ * (t - a * x) := by
        apply mul_left_cancel₀ hβ
        calc
          beta V v * (x - v * t) = wξ * (beta V v * (t - a * x)) := h
          _ = beta V v * (wξ * (t - a * x)) := by ring
      calc
        x * (1 + v * wξ / V ^ 2) = x * (1 + a * wξ) := by dsimp [a]; ring
        _ = (wξ + v) * t := by linear_combination hh
    · intro h
      have hh : x - v * t = wξ * (t - a * x) := by
        have h' : x * (1 + a * wξ) = (wξ + v) * t := by
          calc
            x * (1 + a * wξ) = x * (1 + v * wξ / V ^ 2) := by dsimp [a]; ring
            _ = (wξ + v) * t := h
        linear_combination h'
      calc
        beta V v * (x - v * t) = beta V v * (wξ * (t - a * x)) := by rw [hh]
        _ = wξ * (beta V v * (t - a * x)) := by ring
  have htime (hx : x = (wξ + v) / d * t) :
      beta V v * (t - a * x) = s / d * t := by
    have hxD : x * (1 + a * wξ) = (wξ + v) * t := by
      have hx' : x * d = (wξ + v) * t := by
        rw [hx]
        field_simp [show d ≠ 0 from hd]
      simpa only [hds] using hx'
    have ht : (t - a * x) * d = s ^ 2 * t := by
      calc
        (t - a * x) * d = (1 - v * a) * t := by
          rw [hds]
          linear_combination -a * hxD
        _ = s ^ 2 * t := by rw [hs2]
    have hβs2 : beta V v * s ^ 2 = s := by
      calc
        beta V v * s ^ 2 = (beta V v * s) * s := by ring
        _ = s := by rw [hβs]; ring
    have heq : beta V v * (t - a * x) * d = s * t := by
      calc
        beta V v * (t - a * x) * d = beta V v * ((t - a * x) * d) := by ring
        _ = beta V v * (s ^ 2 * t) := by rw [ht]
        _ = s * t := by rw [← mul_assoc, hβs2]
    calc
      beta V v * (t - a * x) = (s * t) / d := (eq_div_iff hd).2 heq
      _ = s / d * t := by ring
  simp only [lorentz, lorPhi, ev, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  change (beta V v * (x - v * t) = wξ * (beta V v * (t - a * x)) ∧
      y = wη * (beta V v * (t - a * x)) ∧ z = 0) ↔
    (x = (wξ + v) / d * t ∧ y = s / d * wη * t ∧ z = 0)
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hx := hfirst.mp h0
    refine ⟨hx, ?_, h2⟩
    rw [htime hx] at h1
    linear_combination h1
  · rintro ⟨hx, hy, hz⟩
    refine ⟨hfirst.mpr hx, ?_, hz⟩
    rw [htime hx]
    linear_combination hy

theorem eq905U : Eq905U := by
  intro V v wξ wη t
  have hsum : 0 ≤ velX V v wξ ^ 2 + velY V v wξ wη ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hw : 0 ≤ wξ ^ 2 + wη ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp
  · simp
  · exact Real.sq_sqrt hsum
  · exact Real.sqrt_nonneg _
  · exact Real.sq_sqrt hw
  · exact Real.sqrt_nonneg _
  · intro hξ
    have hξ0 : wξ ≠ 0 := hξ.ne'
    let r : ℝ := Real.sqrt (1 + (wη / wξ) ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr0 : r ≠ 0 := hr.ne'
    have hmag : wmag wξ wη = wξ * r := by
      unfold wmag
      have hsq : wξ ^ 2 + wη ^ 2 = wξ ^ 2 * (1 + (wη / wξ) ^ 2) := by
        field_simp
      rw [hsq, Real.sqrt_mul (sq_nonneg wξ), Real.sqrt_sq hξ.le]
    constructor
    · rw [hmag]
      change wξ * r * Real.cos (Real.arctan (wη / wξ)) = wξ
      rw [Real.cos_arctan]
      change wξ * r * (1 / r) = wξ
      field_simp
    · rw [hmag]
      change wξ * r * Real.sin (Real.arctan (wη / wξ)) = wη
      rw [Real.sin_arctan]
      change wξ * r * ((wη / wξ) / r) = wη
      field_simp

theorem eq906U : Eq906U := by
  intro V v w α hv hw hd
  let d : ℝ := 1 + v * w * Real.cos α / V ^ 2
  let n : ℝ :=
    (v ^ 2 + w ^ 2 + 2 * v * w * Real.cos α) -
      (v * w * Real.sin α / V) ^ 2
  have hd' : 0 < d := hd
  have hd0 : d ≠ 0 := hd'.ne'
  have hc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hcore :
      (w * Real.cos α + v) ^ 2 +
          (1 - (v / V) ^ 2) * (w * Real.sin α) ^ 2 = n := by
    dsimp [n]
    calc
      (w * Real.cos α + v) ^ 2 +
          (1 - (v / V) ^ 2) * (w * Real.sin α) ^ 2 =
          v ^ 2 + w ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) +
            2 * v * w * Real.cos α - (v * w * Real.sin α / V) ^ 2 := by ring
      _ = (v ^ 2 + w ^ 2 + 2 * v * w * Real.cos α) -
          (v * w * Real.sin α / V) ^ 2 := by rw [hc]; ring
  have hden : 1 + v * (w * Real.cos α) / V ^ 2 = d := by
    dsimp [d]
    ring
  have hA :
      velX V v (w * Real.cos α) ^ 2 +
          velY V v (w * Real.cos α) (w * Real.sin α) ^ 2 = n / d ^ 2 := by
    calc
      velX V v (w * Real.cos α) ^ 2 +
          velY V v (w * Real.cos α) (w * Real.sin α) ^ 2 =
          ((w * Real.cos α + v) ^ 2 +
            (1 - (v / V) ^ 2) * (w * Real.sin α) ^ 2) / d ^ 2 := by
              simp only [velX, velY, hden, mul_pow, div_pow]
              have hsqrt : 0 ≤ 1 - v ^ 2 / V ^ 2 := by
                simpa only [div_pow] using (one_sub_sq_pos hv).le
              rw [Real.sq_sqrt hsqrt]
              ring
      _ = n / d ^ 2 := by rw [hcore]
  have hn : 0 ≤ n := by
    have heq : n = (velX V v (w * Real.cos α) ^ 2 +
        velY V v (w * Real.cos α) (w * Real.sin α) ^ 2) * d ^ 2 :=
      ((eq_div_iff (pow_ne_zero 2 hd0)).mp hA).symm
    rw [heq]
    positivity
  have hmain : U V v (w * Real.cos α) (w * Real.sin α) = Real.sqrt n / d := by
    have hnonneg : 0 ≤ Real.sqrt n / d :=
      div_nonneg (Real.sqrt_nonneg _) hd'.le
    have hsq : (Real.sqrt n / d) ^ 2 =
        velX V v (w * Real.cos α) ^ 2 +
          velY V v (w * Real.cos α) (w * Real.sin α) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn]
      exact hA.symm
    change Real.sqrt (velX V v (w * Real.cos α) ^ 2 +
      velY V v (w * Real.cos α) (w * Real.sin α) ^ 2) = Real.sqrt n / d
    nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg (velX V v (w * Real.cos α)))
      (sq_nonneg (velY V v (w * Real.cos α) (w * Real.sin α)))),
      Real.sqrt_nonneg (velX V v (w * Real.cos α) ^ 2 +
        velY V v (w * Real.cos α) (w * Real.sin α) ^ 2)]
  refine ⟨?_, rfl, ?_, ?_⟩
  · simpa only [Uprint, n, d] using hmain
  · unfold wmag
    have hsq : (w * Real.cos α) ^ 2 + (w * Real.sin α) ^ 2 = w ^ 2 := by
      calc
        (w * Real.cos α) ^ 2 + (w * Real.sin α) ^ 2 =
            w ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = w ^ 2 := by rw [hc]; ring
    rw [hsq, Real.sqrt_sq hw]
  · unfold Uprint
    have hnum :
        (v ^ 2 + w ^ 2 + 2 * v * w * Real.cos α) -
            (v * w * Real.sin α / V) ^ 2 =
          (w ^ 2 + v ^ 2 + 2 * w * v * Real.cos α) -
            (w * v * Real.sin α / V) ^ 2 := by ring
    have hden' : 1 + v * w * Real.cos α / V ^ 2 =
        1 + w * v * Real.cos α / V ^ 2 := by ring
    rw [hnum, hden']

/-! ## pp. 906–907: the composition of two transformations -/

theorem addVel_denom_pos {V v w : ℝ} (hv : |v| < V) (hw : |w| < V) : 0 < 1 + v * w / V ^ 2 := by
  have hV : 0 < V := V_pos_of_abs_lt hv
  have hV2 : 0 < V ^ 2 := sq_pos_of_pos hV
  have hprod : |v * w| < V ^ 2 := by
    calc
      |v * w| = |v| * |w| := abs_mul v w
      _ ≤ V * |w| := mul_le_mul_of_nonneg_right hv.le (abs_nonneg w)
      _ < V * V := mul_lt_mul_of_pos_left hw hV
      _ = V ^ 2 := by ring
  have hlow : -1 < v * w / V ^ 2 := by
    apply (lt_div_iff₀ hV2).2
    nlinarith [(abs_lt.mp hprod).1]
  linarith

theorem addVel_abs_lt {V v w : ℝ} (hv : |v| < V) (hw : |w| < V) :
    |addVel V v w| < V := by
  have hV : 0 < V := V_pos_of_abs_lt hv
  have hD : 0 < 1 + v * w / V ^ 2 := addVel_denom_pos hv hw
  have hv' := abs_lt.mp hv
  have hw' := abs_lt.mp hw
  have hupper : 0 < V * (1 + v * w / V ^ 2) - (v + w) := by
    have h : 0 < (V - v) * (V - w) / V :=
      div_pos (mul_pos (sub_pos.mpr hv'.2) (sub_pos.mpr hw'.2)) hV
    have heq : V * (1 + v * w / V ^ 2) - (v + w) =
        (V - v) * (V - w) / V := by
      field_simp
      ring
    rw [heq]
    exact h
  have hlower : 0 < V * (1 + v * w / V ^ 2) + (v + w) := by
    have h : 0 < (V + v) * (V + w) / V :=
      div_pos (mul_pos (by linarith [hv'.1]) (by linarith [hw'.1])) hV
    have heq : V * (1 + v * w / V ^ 2) + (v + w) =
        (V + v) * (V + w) / V := by
      field_simp
      ring
    rw [heq]
    exact h
  rw [addVel]
  apply abs_lt.mpr
  constructor
  · apply (lt_div_iff₀ hD).2
    nlinarith
  · apply (div_lt_iff₀ hD).2
    nlinarith

theorem beta_addVel {V v w : ℝ} (hv : |v| < V) (hw : |w| < V) :
    beta V (addVel V v w) = beta V v * beta V w * (1 + v * w / V ^ 2) := by
  have hu : |addVel V v w| < V := addVel_abs_lt hv hw
  have hV : 0 < V := V_pos_of_abs_lt hv
  have hD : 0 < 1 + v * w / V ^ 2 := addVel_denom_pos hv hw
  have hS : 0 < V ^ 2 + v * w := by
    have h := mul_pos hD (sq_pos_of_pos hV)
    have heq : (1 + v * w / V ^ 2) * V ^ 2 = V ^ 2 + v * w := by
      field_simp
    rw [heq] at h
    exact h
  have hu_formula : addVel V v w = (v + w) * V ^ 2 / (V ^ 2 + v * w) := by
    unfold addVel
    field_simp [ne_of_gt hV, ne_of_gt hS]
  have hkey : (V ^ 2 - addVel V v w ^ 2) * (V ^ 2 + v * w) ^ 2 =
      V ^ 2 * (V ^ 2 - v ^ 2) * (V ^ 2 - w ^ 2) := by
    rw [hu_formula]
    field_simp [ne_of_gt hS]
    ring
  have hsq : beta V (addVel V v w) ^ 2 =
      (beta V v * beta V w * (1 + v * w / V ^ 2)) ^ 2 := by
    rw [beta_sq hu, mul_pow, mul_pow, beta_sq hv, beta_sq hw]
    have hs₁ : 0 < V ^ 2 - v ^ 2 := sq_sub_sq_pos hv
    have hs₂ : 0 < V ^ 2 - w ^ 2 := sq_sub_sq_pos hw
    have hs₃ : 0 < V ^ 2 - addVel V v w ^ 2 := sq_sub_sq_pos hu
    field_simp [ne_of_gt hV, ne_of_gt hs₁, ne_of_gt hs₂, ne_of_gt hs₃]
    nlinarith [hkey]
  have hleft : 0 < beta V (addVel V v w) := beta_pos hu
  have hright : 0 < beta V v * beta V w * (1 + v * w / V ^ 2) :=
    mul_pos (mul_pos (beta_pos hv) (beta_pos hw)) hD
  nlinarith

theorem eq906Group : Eq906Group := by
  intro V v w hv hw
  refine ⟨?_, addVel_abs_lt hv hw, ?_⟩
  · intro p
    have hV : V ≠ 0 := ne_of_gt (V_pos_of_abs_lt hv)
    have hD : 1 + v * w / V ^ 2 ≠ 0 := ne_of_gt (addVel_denom_pos hv hw)
    have hS : V ^ 2 + v * w ≠ 0 := by
      have h := mul_pos (addVel_denom_pos hv hw) (sq_pos_of_pos (V_pos_of_abs_lt hv))
      have heq : (1 + v * w / V ^ 2) * V ^ 2 = V ^ 2 + v * w := by
        field_simp
      rw [heq] at h
      exact ne_of_gt h
    funext i
    fin_cases i <;>
      simp [lorentz, lorPhi, beta_addVel hv hw] <;>
      simp only [addVel] <;>
      field_simp [hV, hD, hS] <;>
      ring
  · intro p
    funext i
    fin_cases i <;> simp [lorentz, lorPhi, beta]

theorem lorentz_velocity_inj {V a b : ℝ} (ha : |a| < V)
    (h : ∀ p : Pt, lorentz V a p = lorentz V b p) : a = b := by
  have hx : beta V a = beta V b := by
    have h₀ := congrFun (h (ev 1 0 0 0)) (0 : Fin 4)
    simpa [lorentz, lorPhi, ev] using h₀
  have ht : beta V a * a = beta V b * b := by
    have h₀ := congrFun (h (ev 0 0 0 1)) (0 : Fin 4)
    simp [lorentz, lorPhi, ev] at h₀
    nlinarith [h₀]
  rw [← hx] at ht
  exact mul_left_cancel₀ (ne_of_gt (beta_pos ha)) ht

/-- The velocities form a group too (not printed): the addition is associative. -/
theorem addVel_assoc {V v w u : ℝ} (hv : |v| < V) (hw : |w| < V) (hu : |u| < V) :
    addVel V (addVel V v w) u = addVel V v (addVel V w u) := by
  apply lorentz_velocity_inj (addVel_abs_lt (addVel_abs_lt hv hw) hu)
  intro p
  calc
    lorentz V (addVel V (addVel V v w) u) p =
        lorentz V u (lorentz V (addVel V v w) p) :=
      ((eq906Group V (addVel V v w) u (addVel_abs_lt hv hw) hu).1 p).symm
    _ = lorentz V u (lorentz V w (lorentz V v p)) := by
      rw [← (eq906Group V v w hv hw).1 p]
    _ = lorentz V (addVel V w u) (lorentz V v p) :=
      (eq906Group V w u hw hu).1 (lorentz V v p)
    _ = lorentz V (addVel V v (addVel V w u)) p :=
      (eq906Group V v (addVel V w u) hv (addVel_abs_lt hw hu)).1 p

/-! ## The moved clock's lower bound, the group in one statement (unprinted) -/

/-- The moved clock of p. 904 with the lower bound of the per-second lag times t (`Eq904Lag` states only 0 on the lower
side): for 0 ≤ t, ⅛ t (v/V)⁴ ≤ (t − t√(1 − (v/V)²)) − ½ t v²/V². -/
theorem moved_clock_lower (V v t : ℝ) (hv : |v| < V) (ht : 0 ≤ t) :
    1 / 8 * t * (v / V) ^ 4 ≤ (t - t * Real.sqrt (1 - (v / V) ^ 2)) - 1 / 2 * t * v ^ 2 / V ^ 2 := by
  have h := (eq904Lag V v hv).1
  have e : (t - t * Real.sqrt (1 - (v / V) ^ 2)) - 1 / 2 * t * v ^ 2 / V ^ 2
      = t * ((1 - Real.sqrt (1 - (v / V) ^ 2)) - 1 / 2 * (v / V) ^ 2) := by
    rw [div_pow]; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h ht]

/-- "solche Paralleltransformationen … eine Gruppe bilden" (p. 907) in one statement: for |v|, |w| < V the
composite of `lorentz V v` and `lorentz V w` is `lorentz V u` with |u| < V (closure, `Eq906Group`), v = 0 is the
identity, and −v is an inverse (`Eq902Final`); associativity is that of composition (`addVel_assoc` for the
velocities). -/
theorem lorentz_group (V v w : ℝ) (hv : |v| < V) (hw : |w| < V) :
    (∃ u : ℝ, |u| < V ∧ ∀ p : Pt, lorentz V w (lorentz V v p) = lorentz V u p)
    ∧ (∀ p : Pt, lorentz V 0 p = p)
    ∧ (∃ u : ℝ, |u| < V ∧ ∀ p : Pt, lorentz V u (lorentz V v p) = p) := by
  obtain ⟨h1, h2, h3⟩ := eq906Group V v w hv hw
  refine ⟨⟨addVel V v w, h2, h1⟩, h3, ⟨-v, by rwa [abs_neg], fun p => ?_⟩⟩
  have hp : ev (p 0) (p 1) (p 2) (p 3) = p := by
    funext i; fin_cases i <;> simp [ev]
  have := (eq902Final V v (p 0) (p 1) (p 2) (p 3) hv).2.2.2.2.2.2
  rwa [hp] at this

end Einstein1905.Elektrodynamik
