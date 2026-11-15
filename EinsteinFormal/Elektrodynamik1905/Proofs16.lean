import EinsteinFormal.Elektrodynamik1905.Statements16
import EinsteinFormal.Elektrodynamik1905.Proofs15
import EinsteinFormal.Elektrodynamik1905.Proofs12
import EinsteinFormal.Nov1915.Proofs

/-!
# Proofs of the statements for § 7 of *Zur Elektrodynamik bewegter Körper* (1905)

Proves `EinsteinFormal.Elektrodynamik1905.Statements16`:
* p. 910: the plane wave is the six printed lines by unfolding; its phase is affine in the point with coefficients
  (−ωa/V, −ωb/V, −ωc/V, ω), so each partial of a component is the amplitude times cos Φ times a coefficient
  (`pd_planeWave`); each row of § 6's system and each divergence is then (ω/V) cos Φ times a linear form in the
  amplitudes, so for V ≠ 0, ω ≠ 0 and a unit normal the wave solves the system with both divergences exactly when
  its amplitudes are transverse (`Transverse`: n·E₀ = 0 and H₀ = n × E₀); the forward direction evaluates at the
  point 0, where cos Φ = 1, and cancels ω/V; the converse is a `linear_combination` of the four transverse
  equations and a² + b² + c² = 1 in every row;
* p. 911: the phase at the inverse image `lorentz V (−v) q` is the printed Φ′ with ω′, a′, b′, c′, an identity of
  affine forms needing only β ≠ 0 and 1 − a v/V ≠ 0 (`direction_den_pos`: 0 < 1 − a v/V for |v| < V and a unit
  normal); the six fields of k from leg 15's rule at ψ = 1 are the printed lines with sin Φ′; the Doppler principle
  is ω′/2π with β = 1/√(1 − (v/V)²);
* p. 912: the φ = 0 frequency as the printed root and its limit +∞ as v → −V⁺ (the lower bound 1/(1 + w/V) on a
  right neighbourhood of −V, `approaching_ratio_atTop`, through `Real.tendsto_sqrt_atTop`); the aberration as a′
  with a = cos φ, (a′, b′, c′) again a unit vector (`field_simp` and β²(1 − (v/V)²) = 1), and a′ = −v/V at
  φ = π/2; the amplitude relation for transverse amplitudes: |E₀′|² and |H₀′|² are polynomial after substituting the
  transverse equations (`amplitude_polynomial`), with |H₀|² = |E₀|² (`transverse_cross`: E₀ = H₀ × n and n·H₀ = 0);
  the φ = 0 amplitude and its limit.

Unprinted
remarks: `amplitude_needs_transverse` (the printed A′² fails without the transverse premise: X₀ = 1, the other five
amplitudes 0, has A′² = A²), `wikisource_root_false` (Wikisource's √ in the denominator of A′² is false for the
transverse wave with normal (0, 1, 0)), `one_lt_beta` (β > 1 for v ≠ 0), `transverse_in_k` (the wave of k is
transverse to its own normal: § 6's k-system holds for it by leg 15 and `Eq910Wave` in k reads it off),
`doppler_zero_at_V` (the φ = 0 frequency tends to 0 as v → V⁻, the receding counterpart of the print's v → −V).
-/


namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-! ## p. 911, the Doppler principle; p. 912, two witnesses and β > 1 (proved here) -/

/-! ### p. 911: the Doppler principle; p. 912: two witnesses (proved here) -/

theorem eq911Doppler : Eq911Doppler := by
  intro V v ω φ hv
  refine ⟨?_, rfl⟩
  have h : 0 < 1 - (v / V) ^ 2 := one_sub_sq_pos hv
  have hs : Real.sqrt (1 - (v / V) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold omega' beta
  field_simp

/-- β > 1 for v ≠ 0 (and |v| < V). -/
theorem one_lt_beta {V v : ℝ} (hv : |v| < V) (hv0 : v ≠ 0) : 1 < beta V v := by
  have hV : 0 < V := V_pos_of_abs_lt hv
  have h : 0 < 1 - (v / V) ^ 2 := one_sub_sq_pos hv
  have hs2 : 0 < (v / V) ^ 2 := by positivity
  have hlt : Real.sqrt (1 - (v / V) ^ 2) < 1 := (Real.sqrt_lt' one_pos).mpr (by nlinarith)
  unfold beta
  exact one_lt_one_div (Real.sqrt_pos.mpr h) hlt

/-- The printed amplitude relation of p. 912 fails for amplitudes that are not transverse: an electric amplitude
along the wave normal, X₀ = 1 and the other five amplitudes 0 (a = 1, b = c = 0), has A′² = A² = 1 by the rule of
p. 909, while A²(1 − (v/V)·1)²/(1 − (v/V)²) = (1 − v/V)/(1 + v/V) ≠ 1 for v ≠ 0. -/
theorem amplitude_needs_transverse {V v : ℝ} (hv : |v| < V) (hv0 : v ≠ 0) :
    amp2E (fieldT 1 V v ![1, 0, 0, 0, 0, 0])
      ≠ amp2E ![1, 0, 0, 0, 0, 0] * (1 - v / V * 1) ^ 2 / (1 - (v / V) ^ 2) := by
  have hV : 0 < V := V_pos_of_abs_lt hv
  have h : 0 < 1 - (v / V) ^ 2 := one_sub_sq_pos hv
  have hs0 : v / V ≠ 0 := div_ne_zero hv0 hV.ne'
  have hs1 : v / V ≠ 1 := by
    intro h1
    have : (v / V) ^ 2 = 1 := by rw [h1]; ring
    linarith
  have e5 : (![1, 0, 0, 0, 0, 0] : Fin 6 → ℝ) 5 = 0 := rfl
  have hL : amp2E (fieldT 1 V v ![1, 0, 0, 0, 0, 0]) = 1 := by
    simp [amp2E, fieldT, e5]
  have hA : amp2E ![1, 0, 0, 0, 0, 0] = 1 := by simp [amp2E]
  rw [hL, hA]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = v / V := ⟨_, rfl⟩
  rw [← hs] at h hs0 hs1 ⊢
  intro heq
  rw [eq_div_iff h.ne'] at heq
  have h3 : s * (s - 1) = 0 := by linear_combination (-(1 : ℝ) / 2) * heq
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact hs0 h4
  · exact hs1 (by linarith)

/-- Wikisource's A′² = A²(1 − (v/V) cos φ)²/√(1 − (v/V)²) (a square root in the denominator; the print has none) fails
for the transverse wave with normal (0, 1, 0), electric amplitude (1, 0, 0) and magnetic amplitude
(0, 1, 0) × (1, 0, 0) = (0, 0, −1): by the rule of p. 909 its k-amplitude squared is 1 + β²(v/V)² = β² (the printed
value A²(1 − 0)²/(1 − (v/V)²)), while the Wikisource value is β, and β > 1 for v ≠ 0. -/
theorem wikisource_root_false {V v : ℝ} (hv : |v| < V) (hv0 : v ≠ 0) :
    amp2E (fieldT 1 V v ![1, 0, 0, 0, 0, -1])
      ≠ amp2E ![1, 0, 0, 0, 0, -1] * (1 - v / V * 0) ^ 2 / Real.sqrt (1 - (v / V) ^ 2) := by
  have hb1 : 1 < beta V v := one_lt_beta hv hv0
  have hkey : beta V v ^ 2 * (1 - (v / V) ^ 2) = 1 := beta_sq_mul hv
  have f5 : (![1, 0, 0, 0, 0, -1] : Fin 6 → ℝ) 5 = -1 := rfl
  have hL : amp2E (fieldT 1 V v ![1, 0, 0, 0, 0, -1]) = beta V v ^ 2 := by
    simp [amp2E, fieldT, f5]
    linear_combination (-1 : ℝ) * hkey
  have hR : amp2E ![1, 0, 0, 0, 0, -1] * (1 - v / V * 0) ^ 2 / Real.sqrt (1 - (v / V) ^ 2) = beta V v := by
    simp [amp2E, beta]
  rw [hL, hR]
  intro h
  have : beta V v * (beta V v - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h4 | h4
  · linarith
  · linarith

/-! ## pp. 910–911: the wave, the phase, the fields of k -/

theorem phase_affine (ω a b c V : ℝ) :
    phase ω a b c V = fun p : Pt =>
      (∑ j, (![-ω * a / V, -ω * b / V, -ω * c / V, ω] : Fin 4 → ℝ) j * p j) + 0 := by
  funext p
  simp only [phase, Fin.sum_univ_four, Matrix.cons_val, add_zero]
  ring

/-- Each component of the plane wave is differentiable (sin of an affine function of the point). -/
theorem planeWave_differentiable (A : Fin 6 → ℝ) (ω a b c V : ℝ) (i : Fin 6) :
    Differentiable ℝ (fun p => planeWave A ω a b c V p i) := by
  unfold planeWave phase
  fun_prop

theorem pd_planeWave (A : Fin 6 → ℝ) (ω a b c V : ℝ)
    (i : Fin 6) (j : Fin 4) (p : Pt) :
    pd (fun q => planeWave A ω a b c V q i) j p =
      A i * Real.cos (phase ω a b c V p) *
        (![-ω * a / V, -ω * b / V, -ω * c / V, ω] : Fin 4 → ℝ) j := by
  have hφ : DifferentiableAt ℝ (phase ω a b c V) p := by
    unfold phase
    fun_prop
  have hpd : pd (phase ω a b c V) j p =
      (![-ω * a / V, -ω * b / V, -ω * c / V, ω] : Fin 4 → ℝ) j := by
    rw [phase_affine]
    exact pd_affine _ 0 j p
  have hs := (hφ.hasFDerivAt.sin).const_mul (A i)
  change fderiv ℝ (fun q => A i * Real.sin (phase ω a b c V q)) p (Pi.single j 1) = _
  rw [hs.fderiv]
  simp only [smul_apply, smul_eq_mul]
  change A i * (Real.cos (phase ω a b c V p) * pd (phase ω a b c V) j p) = _
  rw [hpd]
  ring

theorem eq910Wave : Eq910Wave := by
  intro V ω a b c A
  refine ⟨fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro hV hω hd
  change a ^ 2 + b ^ 2 + c ^ 2 = 1 at hd
  constructor
  · rintro ⟨hM, hE, hH⟩
    have hM0 := hM (0 : Pt)
    have hE0 := hE (0 : Pt)
    simp [pd_planeWave, phase] at hM0 hE0
    rcases hM0 with ⟨hX, hL, hY, hM, hZ, hN⟩
    have hc : ω / V ≠ 0 := div_ne_zero hω hV
    have cancel {x y : ℝ} (h : (ω / V) * x = (ω / V) * y) : x = y :=
      mul_left_cancel₀ hc h
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply cancel
      linear_combination -hE0
    · apply cancel
      linear_combination hL
    · apply cancel
      linear_combination hM
    · apply cancel
      linear_combination hN
  · rintro ⟨hE, hL, hM, hN⟩
    have hX : A 0 = c * A 4 - b * A 5 := by
      rw [hM, hN]
      linear_combination -(A 0) * hd + a * hE
    have hY : A 1 = a * A 5 - c * A 3 := by
      rw [hN, hL]
      linear_combination -(A 1) * hd + b * hE
    have hZ : A 2 = b * A 3 - a * A 4 := by
      rw [hL, hM]
      linear_combination -(A 2) * hd + c * hE
    have hH : a * A 3 + b * A 4 + c * A 5 = 0 := by
      rw [hL, hM, hN]
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro p
      simp only [pd_planeWave, Matrix.cons_val]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · linear_combination (ω / V * Real.cos (phase ω a b c V p)) * hX
      · linear_combination (ω / V * Real.cos (phase ω a b c V p)) * hL
      · linear_combination (ω / V * Real.cos (phase ω a b c V p)) * hY
      · linear_combination (ω / V * Real.cos (phase ω a b c V p)) * hM
      · linear_combination (ω / V * Real.cos (phase ω a b c V p)) * hZ
      · linear_combination (ω / V * Real.cos (phase ω a b c V p)) * hN
    · intro p
      simp only [pd_planeWave, Matrix.cons_val]
      linear_combination -(ω / V * Real.cos (phase ω a b c V p)) * hE
    · intro p
      simp only [pd_planeWave, Matrix.cons_val]
      linear_combination -(ω / V * Real.cos (phase ω a b c V p)) * hH

theorem direction_den_pos {V v a b c : ℝ} (hv : |v| < V)
    (hd : IsDirection a b c) : 0 < 1 - a * (v / V) := by
  have hV : 0 < V := V_pos_of_abs_lt hv
  have ha : a ^ 2 ≤ 1 := by
    change a ^ 2 + b ^ 2 + c ^ 2 = 1 at hd
    nlinarith only [hd, sq_nonneg b, sq_nonneg c]
  have ha' : |a| ≤ 1 := (sq_le_one_iff_abs_le_one a).mp ha
  have hv' : |v / V| < 1 := by
    rw [abs_div, abs_of_pos hV, div_lt_one hV]
    exact hv
  have hm : |a * (v / V)| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha' (abs_nonneg _)) (by
      simpa only [one_mul] using hv')
  have := (abs_lt.mp hm).2
  linarith

theorem eq911Phase : Eq911Phase := by
  intro V v ω a b c hv hd
  refine ⟨fun q => rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro q
  have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  have hb : beta V v ≠ 0 := (beta_pos hv).ne'
  have hden : 1 - a * (v / V) ≠ 0 := (direction_den_pos hv hd).ne'
  have hden' : V - v * a ≠ 0 := by
    have he : V - v * a = V * (1 - a * (v / V)) := by
      field_simp
    rw [he]
    exact mul_ne_zero hV hden
  simp only [phase, phase', omega', a', b', c', lorentz, lorPhi, beta_neg,
    Matrix.cons_val, one_mul, neg_div]
  field_simp [hV, hb, hden, hden']
  ring

theorem eq911Fields : Eq911Fields := by
  intro V v ω a b c A hv hd q
  have hp := (eq911Phase V v ω a b c hv hd).2.2.2.2.2 q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [prime6, fieldT, planeWave, Matrix.cons_val, one_mul, hp] <;> ring

/-- The amplitudes of the wave in k are transverse to the wave normal of k, given that this normal is a unit vector
(proved separately): the k-system of § 6 holds for the wave of k by leg 15, and `Eq910Wave` in k reads it off. -/
theorem transverse_in_k_of {V v ω a b c : ℝ} (A : Fin 6 → ℝ) (hv : |v| < V) (hω : ω ≠ 0)
    (hd : IsDirection a b c) (hd' : IsDirection (a' V v a) (b' V v a b) (c' V v a c))
    (hT : Transverse A a b c) :
    Transverse (fieldT 1 V v A) (a' V v a) (b' V v a b) (c' V v a c) := by
  have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  have hω' : omega' V v ω a ≠ 0 :=
    mul_ne_zero (mul_ne_zero hω (beta_pos hv).ne') (direction_den_pos hv hd).ne'
  let E := planeWave A ω a b c V
  have hs := ((eq910Wave V ω a b c A).2 hV hω hd).mpr hT
  have hdiff : Differentiable6 (fun p => E p 0) (fun p => E p 1) (fun p => E p 2)
      (fun p => E p 3) (fun p => E p 4) (fun p => E p 5) :=
    ⟨planeWave_differentiable A ω a b c V 0, planeWave_differentiable A ω a b c V 1,
      planeWave_differentiable A ω a b c V 2, planeWave_differentiable A ω a b c V 3,
      planeWave_differentiable A ω a b c V 4, planeWave_differentiable A ω a b c V 5⟩
  have hvals : vals (fun p => E p 0) (fun p => E p 1) (fun p => E p 2)
      (fun p => E p 3) (fun p => E p 4) (fun p => E p 5) = E := by
    funext p i
    fin_cases i <;> rfl
  have hprime : prime 1 V v (fun p => E p 0) (fun p => E p 1) (fun p => E p 2)
      (fun p => E p 3) (fun p => E p 4) (fun p => E p 5) = prime6 1 V v E := by
    unfold prime
    rw [hvals]
  have hM := (eq909Final V v (fun p => E p 0) (fun p => E p 1) (fun p => E p 2)
    (fun p => E p 3) (fun p => E p 4) (fun p => E p 5) hv).2 hdiff hs.1 hs.2.1 hs.2.2
  have hD := primed_divFree hv hdiff hs.1 hs.2.1 hs.2.2
  rw [hprime] at hM hD
  have hwave : prime6 1 V v E =
      planeWave (fieldT 1 V v A) (omega' V v ω a) (a' V v a)
        (b' V v a b) (c' V v a c) V := by
    funext q i
    rcases eq911Fields V v ω a b c A hv hd q with ⟨h0, h1, h2, h3, h4, h5⟩
    fin_cases i
    · simpa only [planeWave, fieldT, phase', Fin.reduceFinMk, Matrix.cons_val,
        one_mul] using h0
    · simpa only [planeWave, fieldT, phase', Fin.reduceFinMk, Matrix.cons_val,
        one_mul] using h1
    · simpa only [planeWave, fieldT, phase', Fin.reduceFinMk, Matrix.cons_val,
        one_mul] using h2
    · simpa only [planeWave, fieldT, phase', Fin.reduceFinMk, Matrix.cons_val,
        one_mul] using h3
    · simpa only [planeWave, fieldT, phase', Fin.reduceFinMk, Matrix.cons_val,
        one_mul] using h4
    · simpa only [planeWave, fieldT, phase', Fin.reduceFinMk, Matrix.cons_val,
        one_mul] using h5
  rw [hwave] at hM hD
  exact ((eq910Wave V (omega' V v ω a) (a' V v a) (b' V v a b) (c' V v a c)
    (fieldT 1 V v A)).2 hV hω' hd').mp ⟨hM, hD⟩

/-! ## p. 912: the amplitude, the aberration, the two limits -/

/-- Transverse amplitudes with a unit normal: (X₀, Y₀, Z₀) = (L₀, M₀, N₀) × (a, b, c), the magnetic amplitude is
normal to the wave normal, and |H₀|² = |E₀|². -/
theorem transverse_cross {a b c : ℝ} (A : Fin 6 → ℝ) (hd : IsDirection a b c) (hT : Transverse A a b c) :
    A 0 = A 4 * c - A 5 * b ∧ A 1 = A 5 * a - A 3 * c ∧ A 2 = A 3 * b - A 4 * a
      ∧ a * A 3 + b * A 4 + c * A 5 = 0 ∧ amp2H A = amp2E A := by
  rcases hT with ⟨ht, h3, h4, h5⟩
  change a ^ 2 + b ^ 2 + c ^ 2 = 1 at hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h4, h5]
    linear_combination a * ht - A 0 * hd
  · rw [h3, h5]
    linear_combination b * ht - A 1 * hd
  · rw [h3, h4]
    linear_combination c * ht - A 2 * hd
  · rw [h3, h4, h5]
    ring
  · simp only [amp2H, amp2E, h3, h4, h5]
    linear_combination (A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2) * hd -
      (a * A 0 + b * A 1 + c * A 2) * ht

theorem amplitude_polynomial (x y z a b c s B : ℝ)
    (hd : a ^ 2 + b ^ 2 + c ^ 2 = 1) (ht : a * x + b * y + c * z = 0)
    (hB : B ^ 2 * (1 - s ^ 2) = 1) :
    x ^ 2 + (B * (y - s * (a * y - b * x))) ^ 2 +
        (B * (z + s * (c * x - a * z))) ^ 2 =
      (x ^ 2 + y ^ 2 + z ^ 2) * (1 - s * a) ^ 2 * B ^ 2 := by
  linear_combination -x ^ 2 * hB + B ^ 2 * s ^ 2 * x ^ 2 * hd +
    2 * B ^ 2 * s * (1 - s * a) * x * ht

theorem eq912Amplitude : Eq912Amplitude := by
  intro V v a b c A hv hd ht
  have hc := transverse_cross A hd ht
  have hB : beta V v ^ 2 = 1 / (1 - (v / V) ^ 2) :=
    (eq_div_iff (one_sub_sq_pos hv).ne').2 (beta_sq_mul hv)
  have he := amplitude_polynomial (A 0) (A 1) (A 2) a b c (v / V) (beta V v)
    hd ht.1 (beta_sq_mul hv)
  have hh := amplitude_polynomial (A 3) (A 4) (A 5) a b c (v / V) (beta V v)
    hd hc.2.2.2.1 (beta_sq_mul hv)
  refine ⟨?_, ?_, hc.2.2.2.2⟩
  · simp only [amp2E, fieldT, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul]
    rw [ht.2.2.1, ht.2.2.2]
    rw [he, hB]
    ring
  · simp only [amp2H, fieldT, Matrix.cons_val, one_mul]
    rw [hc.2.1, hc.2.2.1]
    calc
      _ = (A 3 ^ 2 + A 4 ^ 2 + A 5 ^ 2) * (1 - v / V * a) ^ 2 * beta V v ^ 2 := by
        convert hh using 1
        ring
      _ = _ := by rw [hB]; ring

theorem approaching_ratio_atTop {V : ℝ} (hV : 0 < V) :
    Filter.Tendsto (fun w : ℝ => (1 - w / V) / (1 + w / V))
      (nhdsWithin (-V) (Set.Ioi (-V))) Filter.atTop := by
  have hid : Filter.Tendsto (fun w : ℝ => w)
      (nhdsWithin (-V) (Set.Ioi (-V))) (nhds (-V)) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Filter.Tendsto (fun w : ℝ => 1 + w / V)
      (nhdsWithin (-V) (Set.Ioi (-V))) (nhds 0) := by
    have h : Filter.Tendsto (fun w : ℝ => 1 + w / V)
        (nhdsWithin (-V) (Set.Ioi (-V))) (nhds (1 + (-V) / V)) :=
      (hid.div_const V).const_add 1
    simpa [hV.ne'] using h
  have hp : Filter.Tendsto (fun w : ℝ => 1 + w / V)
      (nhdsWithin (-V) (Set.Ioi (-V))) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz, eventually_nhdsWithin_of_forall ?_⟩
    intro w hw
    change 0 < 1 + w / V
    have hw' : -1 < w / V := (lt_div_iff₀ hV).2 (by simpa using hw)
    linarith
  have hi := tendsto_inv_nhdsGT_zero.comp hp
  have hn0 : ∀ᶠ w : ℝ in nhds (-V), w < 0 :=
    Iio_mem_nhds (show -V < 0 by linarith)
  have hn : ∀ᶠ w : ℝ in nhdsWithin (-V) (Set.Ioi (-V)), w < 0 :=
    hn0.filter_mono nhdsWithin_le_nhds
  refine Filter.tendsto_atTop_mono' _ ?_ hi
  filter_upwards [hn, eventually_mem_nhdsWithin] with w hw hwV
  have hw' : -1 < w / V := (lt_div_iff₀ hV).2 (by simpa using hwV)
  have hpw : 0 < 1 + w / V := by linarith
  change (1 + w / V)⁻¹ ≤ (1 - w / V) / (1 + w / V)
  rw [inv_eq_one_div, div_le_div_iff_of_pos_right hpw]
  have : w / V ≤ 0 := div_nonpos_of_nonpos_of_nonneg hw.le hV.le
  linarith

theorem eq912AmplitudeZero : Eq912AmplitudeZero := by
  intro V v A2 hv
  have hV := V_pos_of_abs_lt hv
  have hs : |v / V| < 1 := by
    rw [abs_div, abs_of_pos hV, div_lt_one hV]
    exact hv
  have hp : 0 < 1 + v / V := by linarith [(abs_lt.mp hs).1]
  constructor
  · have hD := (one_sub_sq_pos hv).ne'
    generalize hs' : v / V = s at hp hD ⊢
    field_simp [hD, hp.ne']
    ring
  · intro hA
    simpa only [mul_div_assoc] using
      (approaching_ratio_atTop hV).const_mul_atTop hA

theorem eq912DopplerZero : Eq912DopplerZero := by
  intro V v ν hv
  have hV := V_pos_of_abs_lt hv
  have hs : |v / V| < 1 := by
    rw [abs_div, abs_of_pos hV, div_lt_one hV]
    exact hv
  have hm : 0 < 1 - v / V := by linarith [(abs_lt.mp hs).2]
  have hp : 0 < 1 + v / V := by linarith [(abs_lt.mp hs).1]
  have hD := one_sub_sq_pos hv
  constructor
  · have hr : Real.sqrt ((1 - v / V) / (1 + v / V)) =
        (1 - v / V) / Real.sqrt (1 - (v / V) ^ 2) := by
      apply (Real.sqrt_eq_iff_eq_sq (div_nonneg hm.le hp.le)
        (div_nonneg hm.le (Real.sqrt_nonneg _))).2
      rw [div_pow, Real.sq_sqrt hD.le]
      generalize hs' : v / V = s at hp hD ⊢
      field_simp [hD.ne', hp.ne']
      ring
    rw [hr]
    ring
  · intro hν
    exact (Real.tendsto_sqrt_atTop.comp (approaching_ratio_atTop hV)).const_mul_atTop hν

theorem eq912Aberration : Eq912Aberration := by
  intro V v a b c φ hv hd
  have hB := beta_sq_mul hv
  have hBn := (beta_pos hv).ne'
  change a ^ 2 + b ^ 2 + c ^ 2 = 1 at hd
  have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c]
  have has : (a * (v / V)) ^ 2 < 1 := by
    calc
      _ = a ^ 2 * (v / V) ^ 2 := by ring
      _ ≤ 1 * (v / V) ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ < 1 := by linarith [one_sub_sq_pos hv]
  have hden : 0 < 1 - a * (v / V) := by nlinarith [sq_nonneg (a * (v / V) - 1)]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [a', h, mul_comm (v / V)]
  · unfold a' b' c'
    generalize hs' : v / V = s at hB hden ⊢
    field_simp [hden.ne', hBn]
    linear_combination hd + (a ^ 2 - 1) * hB
  · intro h
    simp only [h, Real.cos_pi_div_two, a', zero_sub, zero_mul, sub_zero, div_one]

/-- The receding limit: the φ = 0 frequency ν√((1 − v/V)/(1 + v/V)) tends to 0 as v → V from below. -/
theorem doppler_zero_at_V {V ν : ℝ} (hV : 0 < V) (hν : 0 < ν) :
    Filter.Tendsto (fun w : ℝ => ν * Real.sqrt ((1 - w / V) / (1 + w / V))) (nhdsWithin V (Set.Iio V)) (nhds 0) := by
  have _ := hν
  have hid : Filter.Tendsto (fun w : ℝ => w)
      (nhdsWithin V (Set.Iio V)) (nhds V) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : Filter.Tendsto (fun w : ℝ => w / V)
      (nhdsWithin V (Set.Iio V)) (nhds 1) := by
    simpa only [div_self hV.ne'] using hid.div_const V
  have hn : Filter.Tendsto (fun w : ℝ => 1 - w / V)
      (nhdsWithin V (Set.Iio V)) (nhds 0) := by
    simpa only [sub_self] using hd.const_sub 1
  have hp : Filter.Tendsto (fun w : ℝ => 1 + w / V)
      (nhdsWithin V (Set.Iio V)) (nhds 2) := by
    convert hd.const_add 1 using 1
    norm_num
  have hr : Filter.Tendsto (fun w : ℝ => (1 - w / V) / (1 + w / V))
      (nhdsWithin V (Set.Iio V)) (nhds 0) := by
    have h := hn.div hp (by norm_num : (2 : ℝ) ≠ 0)
    change Filter.Tendsto (fun w : ℝ => (1 - w / V) / (1 + w / V))
      (nhdsWithin V (Set.Iio V)) (nhds ((0 : ℝ) / 2)) at h
    simpa only [zero_div] using h
  have hs := (Real.continuous_sqrt.tendsto 0).comp hr
  simpa only [Real.sqrt_zero, mul_zero, Function.comp_def] using hs.const_mul ν

/-! ## Unprinted -/

/-- The amplitudes of the wave in k are transverse to the wave normal (a′, b′, c′) of k, which is a unit vector by
`eq912Aberration`: the wave of k is again an electrodynamic wave of the form of p. 910 (§ 6's k-system holds for it
by leg 15, and `Eq910Wave` in k reads the transverse structure off). -/
theorem transverse_in_k {V v ω a b c : ℝ} (A : Fin 6 → ℝ) (hv : |v| < V) (hω : ω ≠ 0)
    (hd : IsDirection a b c) (hT : Transverse A a b c) :
    Transverse (fieldT 1 V v A) (a' V v a) (b' V v a b) (c' V v a c) :=
  transverse_in_k_of A hv hω hd (eq912Aberration V v a b c 0 hv hd).2.1 hT

end Einstein1905.Elektrodynamik
