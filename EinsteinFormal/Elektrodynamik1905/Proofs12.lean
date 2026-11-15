import EinsteinFormal.Elektrodynamik1905.Statements12
import EinsteinFormal.Traegheit1905

/-!
# Proofs of the statements for § 3 of *Zur Elektrodynamik bewegter Körper* (1905)

Proves `EinsteinFormal.Elektrodynamik1905.Statements12`:
* the light-signal conditions of pp. 898–899: both sides of the synchronization equation are τ along a line
  s ↦ p₀ + s • w; the chain rule gives their derivatives at 0 as combinations of ∂τ/∂x′, ∂τ/∂y and ∂τ/∂t, and the
  equality of the two sides for x′ > 0 (and at 0) makes the derivatives equal (`UniqueDiffWithinAt.eq_deriv` on
  Ioi 0); the "oder" step is algebra in V ± v;
* the linear solution of p. 899: an affine τ has constant partial derivatives, its coefficients, which the three
  equations and τ(0) = 0 fix up to the factor a;
* the rays of pp. 899–900 and the four lines of p. 900: substitutions, with a = φ√(1 − (v/V)²) and
  √(V² − v²) = V√(1 − (v/V)²);
* p. 901: ξ² + η² + ζ² − V²τ² = φ²(x² + y² + z² − V²t²) by β² = V²/(V² − v²); the double transformation line by line,
  with β(−v) = β(v);
* p. 902: φ(v)φ(−v) = 1 from the identity at one point, the rod's ends, the even symmetry, φ(v)² = 1 with the sign,
  and the final transformation with the two p. 901 properties at φ = 1.

`beta_eq_lorentzFactor` ties β to the E = mc² file's `lorentzFactor`.
-/


namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-! ## β, the "oder" step, the rays, p. 902 -/

/-! ### β and the domain |v| < V -/

theorem V_pos_of_abs_lt {V v : ℝ} (h : |v| < V) : 0 < V := lt_of_le_of_lt (abs_nonneg v) h

theorem one_sub_sq_pos {V v : ℝ} (h : |v| < V) : 0 < 1 - (v / V) ^ 2 := by
  have hV : 0 < V := V_pos_of_abs_lt h
  have h1 : |v / V| < 1 := by
    rw [abs_div, abs_of_pos hV, div_lt_one hV]
    exact h
  have := (sq_lt_one_iff_abs_lt_one (v / V)).mpr h1
  linarith

theorem sq_sub_sq_pos {V v : ℝ} (h : |v| < V) : 0 < V ^ 2 - v ^ 2 := by
  have hV : 0 < V := V_pos_of_abs_lt h
  have h1 := one_sub_sq_pos h
  have : V ^ 2 - v ^ 2 = V ^ 2 * (1 - (v / V) ^ 2) := by field_simp
  rw [this]
  positivity

theorem beta_pos {V v : ℝ} (h : |v| < V) : 0 < beta V v := by
  unfold beta
  exact div_pos one_pos (Real.sqrt_pos.mpr (one_sub_sq_pos h))

theorem beta_sq {V v : ℝ} (h : |v| < V) : beta V v ^ 2 = V ^ 2 / (V ^ 2 - v ^ 2) := by
  have hV : 0 < V := V_pos_of_abs_lt h
  have h1 := one_sub_sq_pos h
  have h2 := sq_sub_sq_pos h
  unfold beta
  rw [div_pow, one_pow, Real.sq_sqrt h1.le]
  field_simp

theorem beta_neg (V v : ℝ) : beta V (-v) = beta V v := by
  unfold beta
  rw [neg_div, neg_sq]

theorem sqrt_sub_sq {V v : ℝ} (h : |v| < V) :
    Real.sqrt (V ^ 2 - v ^ 2) = V * Real.sqrt (1 - (v / V) ^ 2) := by
  have hV : 0 < V := V_pos_of_abs_lt h
  rw [← Real.sqrt_sq hV.le, ← Real.sqrt_mul (sq_nonneg V), Real.sqrt_sq hV.le]
  congr 1
  field_simp

/-- β is the `lorentzFactor` of the E = mc² file (`Traegheit1905.lean`), by definition. -/
theorem beta_eq_lorentzFactor (V v : ℝ) : beta V v = Einstein1905.Traegheit.lorentzFactor V v := rfl

/-! ### p. 899: the "oder" step -/

theorem eq899PDE : Eq899PDE := by
  intro V v T X h
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hm : V - v ≠ 0 := (by linarith : (0 : ℝ) < V - v).ne'
  have hp : V + v ≠ 0 := (by linarith : (0 : ℝ) < V + v).ne'
  have hd : V ^ 2 - v ^ 2 ≠ 0 := (sq_sub_sq_pos h).ne'
  constructor
  · intro hh
    have hX : X = 1 / 2 * (1 / (V - v) + 1 / (V + v)) * T - 1 / (V - v) * T := by linarith
    rw [hX]
    field_simp
    ring
  · intro hh
    have hX : X = -(v / (V ^ 2 - v ^ 2) * T) := by linarith
    rw [hX]
    field_simp
    ring

/-! ### pp. 899–900: the rays -/

theorem eq900Xi : Eq900Xi := by
  intro V v a t x x' h hx hx'
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hm : V - v ≠ 0 := (by linarith : (0 : ℝ) < V - v).ne'
  have hp : V + v ≠ 0 := (by linarith : (0 : ℝ) < V + v).ne'
  have hd : V ^ 2 - v ^ 2 ≠ 0 := (sq_sub_sq_pos h).ne'
  subst hx'
  subst hx
  constructor
  · field_simp
  · simp only [tauA, ev]
    simp
    field_simp
    ring

theorem eq900EtaZeta : Eq900EtaZeta := by
  intro V v a t y z h
  have hs : Real.sqrt (V ^ 2 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sq_sub_sq_pos h)).ne'
  constructor
  · intro hy
    subst hy
    simp [tauA, ev]
    field_simp
  · intro hz
    subst hz
    simp [tauA, ev]
    field_simp

/-! ### p. 902 -/

theorem eq902Identity_of (hD : Eq901Double) : Eq902Identity := by
  intro V v φp φm h hid
  have hq := hD V v φp φm 0 0 0 1 h
  dsimp only at hq
  obtain ⟨⟨h3, h3'⟩, -, -, -⟩ := hq
  have hc := congrFun (hid (ev 0 0 0 1)) 3
  have he : ev 0 0 0 1 3 = 1 := by simp [ev]
  rw [he] at hc
  linarith

theorem eq902Rod : Eq902Rod := by
  intro V v φ l x y z t h hφ
  have hb : beta V v ≠ 0 := (beta_pos h).ne'
  have e0 : lorPhi φ V v (ev x y z t) 0 = φ * beta V v * (x - v * t) := by simp [lorPhi, ev]
  have e1 : lorPhi φ V v (ev x y z t) 1 = φ * y := by simp [lorPhi, ev]
  have e2 : lorPhi φ V v (ev x y z t) 2 = φ * z := by simp [lorPhi, ev]
  rw [e0, e1, e2]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · have := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hφ hb)
      linarith
    · rw [eq_div_iff hφ]
      linarith [h1]
    · exact (mul_eq_zero.mp h2).resolve_left hφ
  · rintro ⟨hx, hy, hz⟩
    subst hx hy hz
    refine ⟨by ring, ?_, by ring⟩
    field_simp

theorem eq902Even : Eq902Even := by
  intro φ v l hl hp hm h
  rw [div_eq_div_iff hp hm] at h
  exact (mul_left_cancel₀ hl h).symm

theorem eq902One : Eq902One := by
  intro φ v h1 h2 h3
  rw [← h2] at h1
  have hf : (φ v - 1) * (φ v + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp hf with hh | hh
  · linarith
  · linarith

/-- The two printed relations of p. 902 alone do not force φ(v) = 1: the constant −1 satisfies both. -/
theorem phi_neg_one : ∃ φ : ℝ → ℝ, ∀ v, φ v * φ (-v) = 1 ∧ φ v = φ (-v) ∧ φ v ≠ 1 :=
  ⟨fun _ => -1, fun _ => by norm_num⟩

theorem eq902Final_of (hS : Eq901Sphere) (hD : Eq901Double) : Eq902Final := by
  intro V v x y z t h
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp [lorentz, lorPhi, ev]
  · simp [lorentz, lorPhi, ev]
  · simp [lorentz, lorPhi, ev]
  · simp [lorentz, lorPhi, ev]
  · intro hs
    simpa [lorentz] using hS V v 1 x y z t h hs
  · have hq := hD V v 1 1 x y z t h
    dsimp only at hq
    obtain ⟨⟨h3, h3'⟩, ⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hq
    unfold lorentz
    funext i
    fin_cases i
    · simpa [ev] using h0.trans h0'
    · simpa [ev] using h1.trans h1'
    · simpa [ev] using h2.trans h2'
    · simpa [ev] using h3.trans h3'

/-! ## pp. 898–899: the light-signal conditions differentiated at x′ = 0 -/

theorem affine_hasDerivAt (τ : Pt → ℝ) (p w : Pt)
    (hτ : DifferentiableAt ℝ τ p) :
    HasDerivAt (fun s : ℝ => τ (p + s • w)) (fderiv ℝ τ p w) 0 := by
  have hw : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p
  have hτ' : HasFDerivAt τ (fderiv ℝ τ p) (p + (0 : ℝ) • w) := by
    simpa using hτ.hasFDerivAt
  simpa only [Function.comp_def] using hτ'.comp_hasDerivAt (0 : ℝ) hw

theorem deriv_eq_of_eq_pos {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (h0 : f 0 = g 0) (hpos : ∀ s : ℝ, 0 < s → f s = g s) : a = b := by
  have hg' : HasDerivWithinAt g a (Set.Ioi 0) 0 :=
    hf.hasDerivWithinAt.congr (fun s hs => (hpos s hs).symm) h0.symm
  exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hg' hg.hasDerivWithinAt

theorem midpoint_deriv (τ : Pt → ℝ) (p w₁ w₂ : Pt)
    (hτ : DifferentiableAt ℝ τ p)
    (hpos : ∀ s : ℝ, 0 < s →
      (1 / 2 : ℝ) * (τ p + τ (p + s • w₂)) = τ (p + s • w₁)) :
    (1 / 2 : ℝ) * fderiv ℝ τ p w₂ = fderiv ℝ τ p w₁ := by
  have h₂ := affine_hasDerivAt τ p w₂ hτ
  have h₁ := affine_hasDerivAt τ p w₁ hτ
  have hl : HasDerivAt
      (fun s : ℝ => (1 / 2 : ℝ) * (τ p + τ (p + s • w₂)))
      ((1 / 2 : ℝ) * fderiv ℝ τ p w₂) 0 := by
    simpa using (h₂.const_add (τ p)).const_mul (1 / 2 : ℝ)
  apply deriv_eq_of_eq_pos hl h₁
  · simp only [zero_smul, add_zero]
    ring
  · exact hpos

theorem ev_add_time (x y z t c s : ℝ) :
    ev x y z (t + c * s) =
      ev x y z t + s • (c • Pi.single (3 : Fin 4) (1 : ℝ)) := by
  funext i
  fin_cases i <;> simp [ev, mul_comm]

theorem ev_add_x_time (x y z t c s : ℝ) :
    ev (x + s) y z (t + c * s) =
      ev x y z t + s • (Pi.single (0 : Fin 4) (1 : ℝ) +
        c • Pi.single (3 : Fin 4) (1 : ℝ)) := by
  funext i
  fin_cases i <;> simp [ev, mul_comm]

theorem ev_add_y_time (x y z t c s : ℝ) :
    ev x (y + s) z (t + c * s) =
      ev x y z t + s • (Pi.single (1 : Fin 4) (1 : ℝ) +
        c • Pi.single (3 : Fin 4) (1 : ℝ)) := by
  funext i
  fin_cases i <;> simp [ev, mul_comm]

theorem ev_add_z_time (x y z t c s : ℝ) :
    ev x y (z + s) (t + c * s) =
      ev x y z t + s • (Pi.single (2 : Fin 4) (1 : ℝ) +
        c • Pi.single (3 : Fin 4) (1 : ℝ)) := by
  funext i
  fin_cases i <;> simp [ev, mul_comm]

theorem eq898 : Eq898 := by
  intro V v τ x₀ y₀ z₀ t _hV hτ hsync
  let p := ev x₀ y₀ z₀ t
  let c := 1 / (V - v)
  let d := 1 / (V + v)
  let w₁ : Pt := Pi.single 0 1 + c • Pi.single 3 1
  let w₂ : Pt := (c + d) • Pi.single 3 1
  have hp₁ (s : ℝ) : ev (x₀ + s) y₀ z₀ (t + s / (V - v)) = p + s • w₁ := by
    calc
      _ = ev (x₀ + s) y₀ z₀ (t + c * s) := by congr 1; dsimp [c]; ring
      _ = p + s • w₁ := ev_add_x_time x₀ y₀ z₀ t c s
  have hp₂ (s : ℝ) :
      ev x₀ y₀ z₀ (t + s / (V - v) + s / (V + v)) = p + s • w₂ := by
    calc
      _ = ev x₀ y₀ z₀ (t + (c + d) * s) := by congr 1; dsimp [c, d]; ring
      _ = p + s • w₂ := ev_add_time x₀ y₀ z₀ t (c + d) s
  have hpos : ∀ s : ℝ, 0 < s →
      (1 / 2 : ℝ) * (τ p + τ (p + s • w₂)) = τ (p + s • w₁) := by
    intro s hs
    have h := hsync s hs
    dsimp [tau0, tau1, tau2] at h
    rw [hp₁ s, hp₂ s] at h
    exact h
  have hd := midpoint_deriv τ p w₁ w₂ hτ hpos
  simp only [w₁, w₂, c, d, p, map_smul, map_add, smul_eq_mul, pd] at hd ⊢
  nlinarith only [hd]

theorem eq899YZ : Eq899YZ := by
  intro V v hV
  have hVm : 0 < V - v := by have := (abs_lt.mp hV).2; linarith
  have hVp : 0 < V + v := by have := (abs_lt.mp hV).1; linarith
  have hv2 : 0 ≤ V ^ 2 - v ^ 2 := by nlinarith [mul_pos hVm hVp]
  constructor
  · intro w hw
    constructor
    · intro heq
      have hw2 : w ^ 2 = V ^ 2 - v ^ 2 := by linarith
      exact ((Real.sqrt_eq_iff_eq_sq hv2 hw).2 hw2.symm).symm
    · intro heq
      rw [heq]
      nlinarith [Real.sq_sqrt hv2]
  constructor
  · intro τ x₀ y₀ z₀ t hτ hsync
    let p := ev x₀ y₀ z₀ t
    let c := 1 / Real.sqrt (V ^ 2 - v ^ 2)
    let w₁ : Pt := Pi.single 1 1 + c • Pi.single 3 1
    let w₂ : Pt := (2 * c) • Pi.single 3 1
    have hp₁ (s : ℝ) :
        ev x₀ (y₀ + s) z₀ (t + s / Real.sqrt (V ^ 2 - v ^ 2)) = p + s • w₁ := by
      calc
        _ = ev x₀ (y₀ + s) z₀ (t + c * s) := by congr 1; dsimp [c]; ring
        _ = p + s • w₁ := ev_add_y_time x₀ y₀ z₀ t c s
    have hp₂ (s : ℝ) :
        ev x₀ y₀ z₀ (t + 2 * s / Real.sqrt (V ^ 2 - v ^ 2)) = p + s • w₂ := by
      calc
        _ = ev x₀ y₀ z₀ (t + (2 * c) * s) := by congr 1; dsimp [c]; ring
        _ = p + s • w₂ := ev_add_time x₀ y₀ z₀ t (2 * c) s
    have hpos : ∀ s : ℝ, 0 < s →
        (1 / 2 : ℝ) * (τ p + τ (p + s • w₂)) = τ (p + s • w₁) := by
      intro s hs
      have h := hsync s hs
      rw [hp₁ s, hp₂ s] at h
      exact h
    have hd := midpoint_deriv τ p w₁ w₂ hτ hpos
    simp only [w₁, w₂, map_smul, map_add, smul_eq_mul, pd] at hd ⊢
    dsimp [c] at hd
    nlinarith only [hd]
  · intro τ x₀ y₀ z₀ t hτ hsync
    let p := ev x₀ y₀ z₀ t
    let c := 1 / Real.sqrt (V ^ 2 - v ^ 2)
    let w₁ : Pt := Pi.single 2 1 + c • Pi.single 3 1
    let w₂ : Pt := (2 * c) • Pi.single 3 1
    have hp₁ (s : ℝ) :
        ev x₀ y₀ (z₀ + s) (t + s / Real.sqrt (V ^ 2 - v ^ 2)) = p + s • w₁ := by
      calc
        _ = ev x₀ y₀ (z₀ + s) (t + c * s) := by congr 1; dsimp [c]; ring
        _ = p + s • w₁ := ev_add_z_time x₀ y₀ z₀ t c s
    have hp₂ (s : ℝ) :
        ev x₀ y₀ z₀ (t + 2 * s / Real.sqrt (V ^ 2 - v ^ 2)) = p + s • w₂ := by
      calc
        _ = ev x₀ y₀ z₀ (t + (2 * c) * s) := by congr 1; dsimp [c]; ring
        _ = p + s • w₂ := ev_add_time x₀ y₀ z₀ t (2 * c) s
    have hpos : ∀ s : ℝ, 0 < s →
        (1 / 2 : ℝ) * (τ p + τ (p + s • w₂)) = τ (p + s • w₁) := by
      intro s hs
      have h := hsync s hs
      rw [hp₁ s, hp₂ s] at h
      exact h
    have hd := midpoint_deriv τ p w₁ w₂ hτ hpos
    simp only [w₁, w₂, map_smul, map_add, smul_eq_mul, pd] at hd ⊢
    dsimp [c] at hd
    nlinarith only [hd]

/-! ## p. 899: the linear solution -/

lemma pd_affine (c : Fin 4 → ℝ) (c₀ : ℝ) (i : Fin 4) (p : Pt) :
    pd (fun q : Pt => (∑ j, c j * q j) + c₀) i p = c i := by
  have h : HasFDerivAt (fun q : Pt => (∑ j, c j * q j) + c₀)
      (∑ j, c j • (ContinuousLinearMap.proj j : Pt →L[ℝ] ℝ)) p := by
    apply HasFDerivAt.add_const
    apply HasFDerivAt.fun_sum
    intro j hj
    exact (hasFDerivAt_apply j p).const_mul (c j)
  simp only [pd, h.fderiv, sum_apply, smul_apply, smul_eq_mul]
  simp [Pi.single_apply, Finset.sum_ite_eq']

theorem eq899Tau : Eq899Tau := by
  intro V v τ hv hlin hzero hpd
  obtain ⟨c, c₀, hc⟩ := hlin
  have hderiv (i : Fin 4) (p : Pt) : pd τ i p = c i := by
    have heq : τ = fun q : Pt => (∑ j, c j * q j) + c₀ := funext hc
    rw [heq]
    exact pd_affine c c₀ i p
  have hc₀ : c₀ = 0 := by
    have h := hc (ev 0 0 0 0)
    simp [ev, Fin.sum_univ_four] at h
    have hz : τ ![0, 0, 0, 0] = 0 := hzero
    exact h.symm.trans hz
  have hpde := (hpd (ev 0 0 0 0)).1
  rw [hderiv, hderiv] at hpde
  have hcy := (hpd (ev 0 0 0 0)).2.1
  rw [hderiv] at hcy
  have hcz := (hpd (ev 0 0 0 0)).2.2
  rw [hderiv] at hcz
  refine ⟨c 3, ?_⟩
  intro p
  rw [hc p]
  simp only [Fin.sum_univ_four]
  simp only [hc₀, hcy, hcz, zero_mul, add_zero]
  dsimp [tauA]
  linear_combination (p 0) * hpde

/-! ## pp. 900–901: the transformation with φ(v), the spherical wave, the double transformation -/

theorem eq900Lorentz : Eq900Lorentz := by
  intro V v a φ x y z t hv ha
  have hV : V ≠ 0 := ne_of_gt (V_pos_of_abs_lt hv)
  have hD : V ^ 2 - v ^ 2 ≠ 0 := ne_of_gt (sq_sub_sq_pos hv)
  have hs : Real.sqrt (1 - (v / V) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (one_sub_sq_pos hv))
  have hβs : beta V v * Real.sqrt (1 - (v / V) ^ 2) = 1 := by
    simp [beta, hs]
  have hfactor : a * V ^ 2 / (V ^ 2 - v ^ 2) = φ * beta V v := by
    calc
      a * V ^ 2 / (V ^ 2 - v ^ 2) = a * (V ^ 2 / (V ^ 2 - v ^ 2)) := by ring
      _ = a * beta V v ^ 2 := by rw [beta_sq hv]
      _ = φ * Real.sqrt (1 - (v / V) ^ 2) * beta V v ^ 2 := by rw [ha]
      _ =
          φ * beta V v * (beta V v * Real.sqrt (1 - (v / V) ^ 2)) := by ring
      _ = φ * beta V v := by rw [hβs]; ring
  have htrans : a * V / Real.sqrt (V ^ 2 - v ^ 2) = φ := by
    rw [ha, sqrt_sub_sq hv]
    calc
      φ * Real.sqrt (1 - (v / V) ^ 2) * V /
          (V * Real.sqrt (1 - (v / V) ^ 2)) =
          φ * (V * Real.sqrt (1 - (v / V) ^ 2)) /
            (V * Real.sqrt (1 - (v / V) ^ 2)) := by congr 1; ring
      _ = φ := by simp [mul_ne_zero hV hs]
  have htime : a * (t - v / (V ^ 2 - v ^ 2) * (x - v * t)) =
      φ * beta V v * (t - v / V ^ 2 * x) := by
    calc
      a * (t - v / (V ^ 2 - v ^ 2) * (x - v * t)) =
          (a * V ^ 2 / (V ^ 2 - v ^ 2)) * (t - v / V ^ 2 * x) := by
            field_simp [hV, hD]
            ring
      _ = φ * beta V v * (t - v / V ^ 2 * x) := by rw [hfactor]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [tauA, lorPhi, ev] using htime
  · simpa [lorPhi, ev] using congrArg (fun r : ℝ => r * (x - v * t)) hfactor
  · simpa [lorPhi, ev] using congrArg (fun r : ℝ => r * y) htrans
  · simpa [lorPhi, ev] using congrArg (fun r : ℝ => r * z) htrans
  · simp [lorPhi, ev]
  · simp [lorPhi, ev]
  · simp [lorPhi, ev]
  · simp [lorPhi, ev]
  · rfl

theorem eq901Sphere : Eq901Sphere := by
  intro V v φ x y z t hv hwave
  have hV : V ≠ 0 := ne_of_gt (V_pos_of_abs_lt hv)
  have hD : V ^ 2 - v ^ 2 ≠ 0 := ne_of_gt (sq_sub_sq_pos hv)
  have hcore :
      (beta V v * (x - v * t)) ^ 2 -
          V ^ 2 * (beta V v * (t - v / V ^ 2 * x)) ^ 2 =
        x ^ 2 - V ^ 2 * t ^ 2 := by
    simp only [mul_pow, beta_sq hv]
    field_simp [hV, hD]
    ring
  have hscaled :
      (beta V v * (x - v * t)) ^ 2 + y ^ 2 + z ^ 2 =
        V ^ 2 * (beta V v * (t - v / V ^ 2 * x)) ^ 2 := by
    nlinarith [hcore, hwave]
  change (φ * beta V v * (x - v * t)) ^ 2 + (φ * y) ^ 2 + (φ * z) ^ 2 =
    V ^ 2 * (φ * beta V v * (t - v / V ^ 2 * x)) ^ 2
  calc
    (φ * beta V v * (x - v * t)) ^ 2 + (φ * y) ^ 2 + (φ * z) ^ 2 =
        φ ^ 2 * ((beta V v * (x - v * t)) ^ 2 + y ^ 2 + z ^ 2) := by ring
    _ = φ ^ 2 * (V ^ 2 * (beta V v * (t - v / V ^ 2 * x)) ^ 2) := by
      rw [hscaled]
    _ = V ^ 2 * (φ * beta V v * (t - v / V ^ 2 * x)) ^ 2 := by ring

theorem eq901Double : Eq901Double := by
  intro V v φp φm x y z t hv
  have hV : V ≠ 0 := ne_of_gt (V_pos_of_abs_lt hv)
  have hD : V ^ 2 - v ^ 2 ≠ 0 := ne_of_gt (sq_sub_sq_pos hv)
  have htimecore :
      beta V v ^ 2 * ((t - v / V ^ 2 * x) + v / V ^ 2 * (x - v * t)) = t := by
    rw [beta_sq hv]
    field_simp [hV, hD]
    ring
  have hxcore :
      beta V v ^ 2 * ((x - v * t) + v * (t - v / V ^ 2 * x)) = x := by
    rw [beta_sq hv]
    field_simp [hV, hD]
    ring
  have htime :
      φm * beta V (-v) *
          (φp * beta V v * (t - v / V ^ 2 * x) +
            v / V ^ 2 * (φp * beta V v * (x - v * t))) =
        φp * φm * t := by
    rw [beta_neg]
    calc
      φm * beta V v *
          (φp * beta V v * (t - v / V ^ 2 * x) +
            v / V ^ 2 * (φp * beta V v * (x - v * t))) =
          φp * φm * (beta V v ^ 2 *
            ((t - v / V ^ 2 * x) + v / V ^ 2 * (x - v * t))) := by ring
      _ = φp * φm * t := by rw [htimecore]
  have hx :
      φm * beta V (-v) *
          (φp * beta V v * (x - v * t) +
            v * (φp * beta V v * (t - v / V ^ 2 * x))) =
        φp * φm * x := by
    rw [beta_neg]
    calc
      φm * beta V v *
          (φp * beta V v * (x - v * t) +
            v * (φp * beta V v * (t - v / V ^ 2 * x))) =
          φp * φm * (beta V v ^ 2 *
            ((x - v * t) + v * (t - v / V ^ 2 * x))) := by ring
      _ = φp * φm * x := by rw [hxcore]
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [lorPhi, ev, neg_div, sub_neg_eq_add]
  · simpa [lorPhi, ev] using htime
  · simp [lorPhi, ev]
  · simpa [lorPhi, ev] using hx
  · simp [lorPhi, ev]
  · simp [lorPhi, ev, mul_comm, mul_left_comm]
  · simp [lorPhi, ev]
  · simp [lorPhi, ev, mul_comm, mul_left_comm]

/-! ## The converse of the linear solution (unprinted) -/

/-- The converse of `Eq899Tau` (unprinted): `tauA a V v` is linear, is 0 at the origin, and satisfies the three
equations of p. 899 at every point. With `Eq899Tau`, the solutions of p. 899 are exactly the `tauA a V v`. -/
theorem tauA_solves (a V v : ℝ) :
    IsLinearFn (tauA a V v) ∧ tauA a V v (ev 0 0 0 0) = 0 ∧
      ∀ p : Pt, pd (tauA a V v) 0 p + v / (V ^ 2 - v ^ 2) * pd (tauA a V v) 3 p = 0
        ∧ pd (tauA a V v) 1 p = 0 ∧ pd (tauA a V v) 2 p = 0 := by
  have hfun : tauA a V v =
      fun q : Pt => (∑ j, (![-(a * (v / (V ^ 2 - v ^ 2))), 0, 0, a] : Fin 4 → ℝ) j * q j) + 0 := by
    funext q
    simp [tauA, Fin.sum_univ_four]
    ring
  refine ⟨⟨_, 0, fun p => by rw [hfun]⟩, by simp [tauA, ev], fun p => ?_⟩
  rw [hfun]
  simp only [pd_affine]
  refine ⟨?_, by simp, by simp⟩
  show -(a * (v / (V ^ 2 - v ^ 2))) + v / (V ^ 2 - v ^ 2) * a = 0
  ring

/-! ## The statements proved through the others -/

theorem eq902Identity : Eq902Identity := eq902Identity_of eq901Double

theorem eq902Final : Eq902Final := eq902Final_of eq901Sphere eq901Double

end Einstein1905.Elektrodynamik
