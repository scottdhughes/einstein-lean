import EinsteinFormal.Elektrodynamik1905.Statements19
import EinsteinFormal.Elektrodynamik1905.Proofs18

/-!
# Proofs of the statements for § 10 of *Zur Elektrodynamik bewegter Körper* (1905)

Proves `EinsteinFormal.Elektrodynamik1905.Statements19`:
* p. 917, rows 1–3: `RestLaw` with the fields of K is the three printed rows by unfolding (`vals`); the print's
  normalization (the electron at the origin at t = 0 has τ = ξ = η = ζ = 0 for every V, v) by unfolding `lorentz`;
* p. 918, rows 1–10: the law in k is the same predicate with the fields `prime 1 V v …` and the functions Ξ, H, Z′ of
  τ; τ, ξ, η, ζ along the worldline are the four coordinates of `lorentz V v` of the electron's event (`kcoords`); the
  fields of k at the image of a K-event are X, β(Y − (v/V)N), β(Z + (v/V)M) by leg 15's definition and leg 12's
  inverse `lorentz V (−v) ∘ lorentz V v = id` (`lorentz_inv_point`, `prime_lorentz`);
* p. 918, the transformation of the equations of motion (`Eq918Chain`): τ is affine in x, so τ′ = β(1 − (v/V²)x′)
  everywhere and 1/β where x′ = v (β²(1 − (v/V)²) = 1); Ξ ∘ τ = ξ = β(x − vt) differentiated once gives
  Ξ′(τ)τ′ = β(x′ − v), zero at the instant, so Ξ′(τ₀) = 0; differentiated again (product and chain rule,
  `stationary_chain`) gives Ξ″(τ₀)τ′(t₀)² + Ξ′(τ₀)τ″(t₀) = βx″, so Ξ″(τ₀) = β³x″; the same for H ∘ τ = y and
  Z′ ∘ τ = z with β²;
* the system (A) (`Eq918A`): the electron's k-event at τ₀ is `lorentz V v` of its K-event (by `KWorldline`), so the
  law in k reads μβ³x″ = εX, μβ²y″ = εβ(Y − (v/V)N), μβ²z″ = εβ(Z + (v/V)M), and μ ≠ 0, β ≠ 0 give (A);
* p. 919 (`Eq919Mass`): the masses are μβ³ and μβ² since β = 1/√(1 − (v/V)²) and β²(1 − (v/V)²) = 1; (A) cleared of
  denominators is rows 1–3, and mass × acceleration = the force of k by `prime_lorentz`;
* p. 920, row 1 (`Eq920Energy`): d/dw[μV²β(w)] = μβ(w)³w for |w| < V (`HasDerivAt.sqrt`, `HasDerivAt.inv`), so
  ∫₀^v μβ³w dw = μV²(β(v) − 1) by the fundamental theorem (`intervalIntegral.integral_eq_sub_of_hasDerivAt`, the
  integrand continuous on [0, v]); along a motion from rest obeying (A)₁, εX x′ = μβ(x′)³x′x″ = d/dt[μV²β(x′(t))] on
  [0, T], so W = μV²(β(x′(T)) − 1) = ∫₀^{x′(T)} μβ³w dw; and W → +∞ as v → V from below since
  √(1 − (v/V)²) → 0⁺ (`Filter.Tendsto.inv_tendsto_nhdsGT_zero`);
* p. 920, row 2 (`Eq920Deflection`): the deflecting powers by definition; "gleich stark" and A_m/A_e = v/V by
  cancelling (ε/μ)(1/β) ≠ 0;
* p. 921, row 1 (`Eq921Potential`): W = εP (`intervalIntegral.integral_const_mul`) and the energy identity;
* p. 921, rows 2–3 (`Eq921Radius`): 1/β = √(1 − (v/V)²) gives the −d²y/dt² identity; at x′ = v > 0, y′ = 0 the
  signed radius of curvature is −v²/y″, so v²/R = −y″, and with (A)₂ at Y = 0,
  R = V²(μ/ε)((v/V)/√(1 − (v/V)²))(1/N).
-/


namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt)

/-! ## p. 917, p. 918 rows 1–10, and the unprinted lemmas on the masses and the hypotheses (proved here) -/

/-- The inverse transformation on events, for |v| < V: `lorentz V (−v) (lorentz V v p) = p` (the last part of
leg 12's `Eq902Final`, restated on a point). -/
theorem lorentz_inv_point {V v : ℝ} (hv : |v| < V) (p : Pt) : lorentz V (-v) (lorentz V v p) = p := by
  have hp : ev (p 0) (p 1) (p 2) (p 3) = p := by
    funext j
    fin_cases j <;> simp [ev]
  simpa only [hp] using (eq902Final V v (p 0) (p 1) (p 2) (p 3) hv).2.2.2.2.2.2

/-- p. 918, rows 5–7, right column: the fields of k at the image `lorentz V v p` of the event p of K are
X′ = X, Y′ = β(Y − (v/V)N), Z′ = β(Z + (v/V)M), the values of K at p. -/
theorem prime_lorentz {V v : ℝ} (hv : |v| < V) (X Y Z L M N : Pt → ℝ) (p : Pt) :
    prime 1 V v X Y Z L M N (lorentz V v p) 0 = X p
    ∧ prime 1 V v X Y Z L M N (lorentz V v p) 1 = beta V v * (Y p - v / V * N p)
    ∧ prime 1 V v X Y Z L M N (lorentz V v p) 2 = beta V v * (Z p + v / V * M p) := by
  simp [prime, prime6, fieldT, vals, lorentz_inv_point hv]

/-- p. 918, rows 4–7, left column, along the worldline: τ = β(t − (v/V²)x), ξ = β(x − vt), η = y, ζ = z. -/
theorem kcoords (V v : ℝ) (x y z : ℝ → ℝ) (t : ℝ) :
    kTime V v x y z t = beta V v * (t - v / V ^ 2 * x t)
    ∧ kXi V v x y z t = beta V v * (x t - v * t)
    ∧ kEta V v x y z t = y t ∧ kZeta V v x y z t = z t := by
  simp [kTime, kXi, kEta, kZeta, worldline, lorentz, lorPhi, ev]

theorem eq917Law : Eq917Law := by
  intro μ ε X Y Z L M N x y z t₀
  refine ⟨?_, ?_⟩
  · simp [RestLaw, worldline, vals]
  · intro V v hx hy hz
    simp [kTime, kXi, kEta, kZeta, worldline, lorentz, lorPhi, ev, hx, hy, hz]

theorem eq918Rest : Eq918Rest := by
  intro V v μ ε X Y Z L M N x y z Ξ H Z' τ₀
  exact ⟨Iff.rfl, fun t => kcoords V v x y z t, fun hv p => prime_lorentz hv X Y Z L M N p⟩

/-- Unprinted: at v = 0 both masses of p. 919 are μ ("die Masse des Elektrons, sofern dasselbe langsam bewegt ist"). -/
theorem mass_at_rest (V μ : ℝ) : longMass V 0 μ = μ ∧ transMass V 0 μ = μ := by
  simp [longMass, transMass]

/-- Unprinted: the longitudinal mass is β times the transverse mass (p. 919, rows 5–6). -/
theorem mass_ratio {V v : ℝ} (μ : ℝ) (hv : |v| < V) : longMass V v μ = beta V v * transMass V v μ := by
  have hs := one_sub_sq_pos hv
  unfold longMass transMass beta
  generalize hr : Real.sqrt (1 - (v / V) ^ 2) = r
  have hr2 : r ^ 2 = 1 - (v / V) ^ 2 := by rw [← hr]; exact Real.sq_sqrt hs.le
  have hr0 : r ≠ 0 := by rw [← hr]; exact (Real.sqrt_pos.mpr hs).ne'
  rw [← hr2]
  field_simp

/-- Unprinted: at v = 0 (k = K, β = 1) the system (A) is the law of p. 917. -/
theorem eqA_at_rest : ∀ (V μ ε : ℝ) (X Y Z L M N : Pt → ℝ) (x y z : ℝ → ℝ) (t₀ : ℝ), μ ≠ 0 →
    ((deriv (deriv x) t₀ = ε / μ * (1 / beta V 0 ^ 3) * X (worldline x y z t₀)
      ∧ deriv (deriv y) t₀ = ε / μ * (1 / beta V 0) * (Y (worldline x y z t₀) - 0 / V * N (worldline x y z t₀))
      ∧ deriv (deriv z) t₀ = ε / μ * (1 / beta V 0) * (Z (worldline x y z t₀) + 0 / V * M (worldline x y z t₀)))
      ↔ RestLaw μ ε (vals X Y Z L M N) x y z t₀) := by
  intro V μ ε X Y Z L M N x y z t₀ hμ
  have hb : beta V 0 = 1 := by simp [beta]
  simp only [hb, RestLaw, vals, zero_div, zero_mul, sub_zero, add_zero, one_pow, div_one, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; field_simp
    · rw [h2]; field_simp
    · rw [h3]; field_simp
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; linarith

/-- Unprinted (consistency): the hypotheses of `Eq918Chain` and `Eq918A` are satisfiable: the uniform motion x = vt,
y = z = 0 of K, described in k by Ξ = H = Z′ = 0 (the electron at rest in k, p. 917: "relativ zu einem längs der
X-Achse mit der konstanten Geschwindigkeit v parallelbewegten Koordinatensystem k ruht"), with the six fields 0, for
which the law of k at τ₀ (the hypothesis of `Eq918A`) holds for every μ, ε. -/
theorem chain_satisfiable : ∀ V v : ℝ, ∃ (x y z Ξ H Z' : ℝ → ℝ) (t₀ : ℝ),
    Twice x ∧ Twice y ∧ Twice z ∧ Twice Ξ ∧ Twice H ∧ Twice Z' ∧ KWorldline V v x y z Ξ H Z'
    ∧ deriv x t₀ = v ∧ deriv y t₀ = 0 ∧ deriv z t₀ = 0
    ∧ ∀ μ ε : ℝ, RestLaw μ ε
        (prime 1 V v (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0))
        Ξ H Z' (kTime V v x y z t₀) := by
  intro V v
  have hlin : Twice (fun t : ℝ => v * t) := by
    refine ⟨differentiable_id.const_mul v, ?_⟩
    have : deriv (fun t : ℝ => v * t) = fun _ => v := by funext t; simp
    rw [this]; exact differentiable_const v
  have hzero : Twice (fun _ : ℝ => (0 : ℝ)) := by
    refine ⟨differentiable_const 0, ?_⟩
    have : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by funext t; simp
    rw [this]; exact differentiable_const 0
  refine ⟨fun t => v * t, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, hlin, hzero, hzero, hzero,
    hzero, hzero, ?_, by simp, by simp, by simp, ?_⟩
  · intro t
    simp [kXi, kEta, kZeta, worldline, lorentz, lorPhi, ev]
  · intro μ ε
    simp [RestLaw, prime, prime6, fieldT, vals]

/-- Unprinted: W = εP (pp. 920–921). -/
theorem work_eq_potential (ε : ℝ) (X : Pt → ℝ) (x : ℝ → ℝ) (T : ℝ) : workX ε X x T = ε * potentialX X x T := by
  unfold workX potentialX
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

/-! ## p. 918: the transformation of the equations of motion and the system (A) -/

theorem stationary_chain (f τ u : ℝ → ℝ) (t₀ a : ℝ)
    (hf : Twice f) (hτ : Differentiable ℝ τ)
    (hτ₂ : DifferentiableAt ℝ (deriv τ) t₀)
    (hfirst : ∀ t, deriv f (τ t) * deriv τ t = u t)
    (hu : HasDerivAt u a t₀) (hu0 : u t₀ = 0) (hτ0 : deriv τ t₀ ≠ 0) :
    deriv f (τ t₀) = 0 ∧ deriv (deriv f) (τ t₀) * deriv τ t₀ ^ 2 = a := by
  have hf0 : deriv f (τ t₀) = 0 :=
    (mul_eq_zero.mp ((hfirst t₀).trans hu0)).resolve_right hτ0
  have hfun : (fun t => deriv f (τ t) * deriv τ t) = u := funext hfirst
  have hd := (((hf.2 (τ t₀)).hasDerivAt.comp t₀ (hτ t₀).hasDerivAt).mul
    hτ₂.hasDerivAt).deriv
  change deriv (fun t => deriv f (τ t) * deriv τ t) t₀ = _ at hd
  rw [hfun, hu.deriv] at hd
  simp only [Function.comp_apply, hf0, zero_mul, add_zero] at hd
  refine ⟨hf0, ?_⟩
  linear_combination -hd

/-- p. 918, the transformation of the equations of motion from k to K at an instant where the electron is at rest
in k: τ′ = 1/β, Ξ′ = H′ = Z′′ = 0 at τ(t₀), Ξ″(τ₀) = β³x″, H″(τ₀) = β²y″, Z′″(τ₀) = β²z″. -/
theorem eq918Chain : Eq918Chain := by
  intro V v x y z Ξ H Z' t₀ hv hx hy hz hΞ hH hZ' hK hx' hy' hz'
  have hτ : kTime V v x y z = fun t => beta V v * (t - v / V ^ 2 * x t) :=
    funext fun t => (kcoords V v x y z t).1
  have hξ : kXi V v x y z = fun t => beta V v * (x t - v * t) :=
    funext fun t => (kcoords V v x y z t).2.1
  have hΞτ : Ξ ∘ kTime V v x y z = kXi V v x y z :=
    funext fun t => (hK t).1
  have hHτ : H ∘ kTime V v x y z = y :=
    funext fun t => (hK t).2.1.trans (kcoords V v x y z t).2.2.1
  have hZτ : Z' ∘ kTime V v x y z = z :=
    funext fun t => (hK t).2.2.trans (kcoords V v x y z t).2.2.2
  have dτ : ∀ t, HasDerivAt (kTime V v x y z)
      (beta V v * (1 - v / V ^ 2 * deriv x t)) t := by
    intro t
    rw [hτ]
    simpa only [Pi.sub_apply, id_eq, mul_one] using
      ((hasDerivAt_id t).sub ((hx.1 t).hasDerivAt.const_mul (v / V ^ 2))).const_mul
        (beta V v)
  have dξ : ∀ t, HasDerivAt (kXi V v x y z) (beta V v * (deriv x t - v)) t := by
    intro t
    rw [hξ]
    simpa only [Pi.sub_apply, id_eq, mul_one] using
      (((hx.1 t).hasDerivAt.sub ((hasDerivAt_id t).const_mul v)).const_mul (beta V v))
  have hdτ : deriv (kTime V v x y z) =
      fun t => beta V v * (1 - v / V ^ 2 * deriv x t) :=
    funext fun t => (dτ t).deriv
  have hτ₂ : DifferentiableAt ℝ (deriv (kTime V v x y z)) t₀ := by
    rw [hdτ]
    exact ((((hx.2 t₀).hasDerivAt.const_mul (v / V ^ 2)).const_sub 1).const_mul
      (beta V v)).differentiableAt
  have hb : beta V v ≠ 0 := (beta_pos hv).ne'
  have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  have hscale : beta V v * (1 - v / V ^ 2 * v) = 1 / beta V v := by
    apply (eq_div_iff hb).2
    have hratio : v / V ^ 2 * v = (v / V) ^ 2 := by
      field_simp [hV]
    rw [hratio]
    linear_combination beta_sq_mul hv
  have hτ0 : deriv (kTime V v x y z) t₀ = 1 / beta V v := by
    rw [(dτ t₀).deriv, hx']
    exact hscale
  have hτne : deriv (kTime V v x y z) t₀ ≠ 0 := by
    rw [hτ0]
    exact one_div_ne_zero hb
  have hfirstΞ : ∀ t, deriv Ξ (kTime V v x y z t) * deriv (kTime V v x y z) t =
      beta V v * (deriv x t - v) := by
    intro t
    rw [← deriv_comp t (hΞ.1 _) (dτ t).differentiableAt, hΞτ]
    exact (dξ t).deriv
  have hfirstH : ∀ t, deriv H (kTime V v x y z t) * deriv (kTime V v x y z) t =
      deriv y t := by
    intro t
    rw [← deriv_comp t (hH.1 _) (dτ t).differentiableAt, hHτ]
  have hfirstZ : ∀ t, deriv Z' (kTime V v x y z t) * deriv (kTime V v x y z) t =
      deriv z t := by
    intro t
    rw [← deriv_comp t (hZ'.1 _) (dτ t).differentiableAt, hZτ]
  obtain ⟨hΞ0, hΞ₂⟩ := stationary_chain Ξ (kTime V v x y z)
    (fun t => beta V v * (deriv x t - v)) t₀ (beta V v * deriv (deriv x) t₀)
    hΞ (fun t => (dτ t).differentiableAt) hτ₂ hfirstΞ
    (((hx.2 t₀).hasDerivAt.sub_const v).const_mul (beta V v))
    (by rw [hx', sub_self, mul_zero]) hτne
  obtain ⟨hH0, hH₂⟩ := stationary_chain H (kTime V v x y z) (deriv y) t₀
    (deriv (deriv y) t₀) hH (fun t => (dτ t).differentiableAt) hτ₂ hfirstH
    (hy.2 t₀).hasDerivAt hy' hτne
  obtain ⟨hZ0, hZ₂⟩ := stationary_chain Z' (kTime V v x y z) (deriv z) t₀
    (deriv (deriv z) t₀) hZ' (fun t => (dτ t).differentiableAt) hτ₂ hfirstZ
    (hz.2 t₀).hasDerivAt hz' hτne
  rw [hτ0] at hΞ₂ hH₂ hZ₂
  field_simp [hb] at hΞ₂ hH₂ hZ₂
  refine ⟨fun t => (dτ t).deriv, hτ0, hΞ0, hH0, hZ0, ?_, ?_, ?_⟩
  · linear_combination hΞ₂
  · linear_combination hH₂
  · linear_combination hZ₂

/-- p. 918, rows 11–13: the system (A). -/
theorem eq918A : Eq918A := by
  intro V v μ ε X Y Z L M N x y z Ξ H Z' t₀ hv hμ hx hy hz hΞ hH hZ' hK hx' hy' hz' hR
  obtain ⟨_, _, _, _, _, hΞ₂, hH₂, hZ₂⟩ :=
    eq918Chain V v x y z Ξ H Z' t₀ hv hx hy hz hΞ hH hZ' hK hx' hy' hz'
  have he : worldline Ξ H Z' (kTime V v x y z t₀) =
      lorentz V v (worldline x y z t₀) := by
    funext i
    fin_cases i
    · exact (hK t₀).1
    · exact (hK t₀).2.1
    · exact (hK t₀).2.2
    · rfl
  obtain ⟨h1, h2, h3⟩ := hR
  obtain ⟨hX, hY, hZ⟩ := prime_lorentz hv X Y Z L M N (worldline x y z t₀)
  rw [he, hX, hΞ₂] at h1
  rw [he, hY, hH₂] at h2
  rw [he, hZ, hZ₂] at h3
  have hb : beta V v ≠ 0 := (beta_pos hv).ne'
  have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero hμ (pow_ne_zero 3 hb))
    field_simp [hμ, hb]
    linear_combination h1
  · apply mul_left_cancel₀ (mul_ne_zero hμ (pow_ne_zero 2 hb))
    field_simp [hμ, hb, hV] at h2 ⊢
    linear_combination h2
  · apply mul_left_cancel₀ (mul_ne_zero hμ (pow_ne_zero 2 hb))
    field_simp [hμ, hb, hV] at h3 ⊢
    linear_combination h3

/-! ## pp. 920–921: the kinetic energy and the potential difference -/

theorem taskB_hasDerivAt_energy {V w : ℝ} (μ : ℝ) (hw : |w| < V) :
    HasDerivAt (fun u => μ * V ^ 2 * beta V u) (μ * beta V w ^ 3 * w) w := by
  have hV : V ≠ 0 := (V_pos_of_abs_lt hw).ne'
  have hq : 0 < 1 - (w / V) ^ 2 := one_sub_sq_pos hw
  have hs : Real.sqrt (1 - (w / V) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hd := (((((hasDerivAt_id w).div_const V).pow 2).const_sub 1).sqrt hq.ne').inv hs
  convert hd.const_mul (μ * V ^ 2) using 1
  · simp only [beta, one_div]
    rfl
  · dsimp
    unfold beta
    field_simp [hV, hs]

theorem taskB_continuousOn_beta {V : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f s) (hlt : ∀ t ∈ s, |f t| < V) :
    ContinuousOn (fun t => beta V (f t)) s := by
  unfold beta
  exact continuousOn_const.div
    (continuousOn_const.sub ((hf.div_const V).pow 2)).sqrt
    (fun t ht => (Real.sqrt_pos.mpr (one_sub_sq_pos (hlt t ht))).ne')

/-- p. 920, row 1, the kinetic energy of the electron: the right member by definition; the middle member, with the μ
the print drops, as ∫₀^v μβ³w dw; W = ∫εX dx along a motion from rest obeying the first of (A); and W → +∞ as
v → V ("W wird also für v = V unendlich groß"). -/
theorem eq920Energy : Eq920Energy := by
  intro V μ
  have hint (v : ℝ) (hv : |v| < V) :
      ∫ w in (0 : ℝ)..v, μ * beta V w ^ 3 * w = kineticEnergy V v μ := by
    have hV := V_pos_of_abs_lt hv
    have hvb := abs_lt.mp hv
    have hlt (w : ℝ) (hw : w ∈ Set.uIcc 0 v) : |w| < V := by
      rcases Set.mem_uIcc.mp hw with hw | hw
      · exact abs_lt.mpr ⟨by linarith only [hV, hw.1], by linarith only [hvb.2, hw.2]⟩
      · exact abs_lt.mpr ⟨by linarith only [hvb.1, hw.1], by linarith only [hV, hw.2]⟩
    have hb := taskB_continuousOn_beta (V := V) continuous_id.continuousOn hlt
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w hw => taskB_hasDerivAt_energy μ (hlt w hw))
      (((continuousOn_const.mul (hb.pow 3)).mul continuous_id.continuousOn).intervalIntegrable)
    calc
      _ = μ * V ^ 2 * beta V v - μ * V ^ 2 * beta V 0 := hi
      _ = kineticEnergy V v μ := by
        simp [beta, kineticEnergy]
        ring
  refine ⟨fun _ => rfl, hint, ?_, ?_⟩
  · intro ε X x T hμ hx hT hlt hx0 hA
    have hx' : ContDiff ℝ 1 (deriv x) := (contDiff_succ_iff_deriv (n := 1)).mp hx |>.2.2
    have hx1 : Differentiable ℝ (deriv x) := hx'.differentiable (by norm_num)
    have hlt' : ∀ t ∈ Set.uIcc 0 T, |deriv x t| < V := by
      simpa only [Set.uIcc_of_le hT] using hlt
    have hb := taskB_continuousOn_beta (V := V) hx'.continuous.continuousOn hlt'
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (taskB_hasDerivAt_energy μ (hlt' t ht)).comp t (hx1 t).hasDerivAt)
      ((((continuousOn_const.mul (hb.pow 3)).mul hx'.continuous.continuousOn).mul
        (hx'.continuous_deriv le_rfl).continuousOn).intervalIntegrable)
    have hwork : workX ε X x T = kineticEnergy V (deriv x T) μ := by
      unfold workX
      calc
        _ = ∫ t in (0 : ℝ)..T,
            μ * beta V (deriv x t) ^ 3 * deriv x t * deriv (deriv x) t := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht' : t ∈ Set.Icc 0 T := by simpa only [Set.uIcc_of_le hT] using ht
          have ha := hA t ht'
          have hb0 : beta V (deriv x t) ≠ 0 := (beta_pos (hlt t ht')).ne'
          field_simp [hμ, hb0] at ha
          linear_combination -(deriv x t) * ha
        _ = μ * V ^ 2 * beta V (deriv x T) - μ * V ^ 2 * beta V (deriv x 0) := hi
        _ = kineticEnergy V (deriv x T) μ := by
          simp [hx0, beta, kineticEnergy]
          ring
    exact ⟨rfl, hwork.trans (hint (deriv x T) (hlt T ⟨hT, le_rfl⟩)).symm, hwork⟩
  · intro hV hμ
    have hc : Continuous (fun v : ℝ => Real.sqrt (1 - (v / V) ^ 2)) :=
      (continuous_const.sub ((continuous_id.div_const V).pow 2)).sqrt
    have hs : Filter.Tendsto (fun v : ℝ => Real.sqrt (1 - (v / V) ^ 2))
        (nhdsWithin V (Set.Iio V)) (nhdsWithin 0 (Set.Ioi 0)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa [hV.ne'] using (hc.tendsto V).mono_left nhdsWithin_le_nhds
      · have hl : ∀ᶠ v in nhdsWithin V (Set.Iio V), -V < v :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith only [hV]))
        have hr : ∀ᶠ v in nhdsWithin V (Set.Iio V), v < V := self_mem_nhdsWithin
        filter_upwards [hl, hr] with v hvl hvr
        exact Real.sqrt_pos.mpr (one_sub_sq_pos (abs_lt.mpr ⟨hvl, hvr⟩))
    have hi := hs.inv_tendsto_nhdsGT_zero
    have hm := hi.const_mul_atTop (mul_pos hμ (pow_pos hV 2))
    have h := Filter.tendsto_atTop_add_const_right _ (-(μ * V ^ 2)) hm
    simpa only [kineticEnergy, one_div, Pi.inv_apply, mul_sub, mul_one,
      ← sub_eq_add_neg] using h

/-- p. 921, row 1: the potential difference P = ∫X dx traversed and the velocity attained. -/
theorem eq921Potential : Eq921Potential := by
  intro V μ ε X x T hμ hε hx hT hlt hx0 hA
  refine ⟨rfl, ?_⟩
  have hw : workX ε X x T = ε * potentialX X x T := by
    unfold workX potentialX
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  have he := ((eq920Energy V μ).2.2.1 ε X x T hμ hx hT hlt hx0 hA).2.2
  calc
    potentialX X x T = kineticEnergy V (deriv x T) μ / ε := by
      apply (eq_div_iff hε).2
      rw [mul_comm, ← hw]
      exact he
    _ = μ / ε * V ^ 2 * (1 / Real.sqrt (1 - (deriv x T / V) ^ 2) - 1) := by
      unfold kineticEnergy
      ring

/-! ## pp. 919–921: the masses, the deflecting powers, the radius of curvature; unprinted -/

/-- p. 919, rows 1–6: (A) rewritten with the masses, and the two masses as "Massenzahl × Beschleunigungszahl =
Kraftzahl" with the force of k and the acceleration of K. -/
theorem eq919Mass : Eq919Mass := by
  intro V v μ ε X Y Z L M N x y z t₀ hv hμ c q
  have hb : beta V v ≠ 0 := (beta_pos hv).ne'
  have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  have hl : longMass V v μ = μ * beta V v ^ 3 := by
    simp only [longMass, beta, div_eq_mul_inv, one_mul, inv_pow]
  have ht : transMass V v μ = μ * beta V v ^ 2 := by
    unfold transMass
    apply (div_eq_iff (one_sub_sq_pos hv).ne').2
    rw [mul_assoc, beta_sq_mul hv, mul_one]
  refine ⟨rfl, rfl, hl, ht, ?_⟩
  intro hA1 hA2 hA3
  have hx : μ * beta V v ^ 3 * deriv (deriv x) t₀ = ε * X c := by
    rw [hA1]
    field_simp [hμ, hb]
  have hy : μ * beta V v ^ 2 * deriv (deriv y) t₀ =
      ε * beta V v * (Y c - v / V * N c) := by
    rw [hA2]
    field_simp [hμ, hb, hV]
  have hz : μ * beta V v ^ 2 * deriv (deriv z) t₀ =
      ε * beta V v * (Z c + v / V * M c) := by
    rw [hA3]
    field_simp [hμ, hb, hV]
  obtain ⟨hpX, hpY, hpZ⟩ := prime_lorentz hv X Y Z L M N c
  refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩, ⟨hz, ?_⟩, ?_, ?_, ?_⟩
  · rw [hpX]
  · rw [hpY]
    ring
  · rw [hpZ]
    ring
  · rw [hl, hx, hpX]
  · rw [ht, hy, hpY]
    ring
  · rw [ht, hz, hpZ]
    ring

/-- p. 920, row 2 and property 1: the deflecting powers and A_m/A_e = v/V. -/
theorem eq920Deflection : Eq920Deflection := by
  intro V v μ ε Y N a
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro h
    rw [h]
    unfold deflectE deflectM
    ring
  · intro hε hμ hv
    have hb : beta V v ≠ 0 := (beta_pos hv).ne'
    have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
    have hc : ε / μ * (1 / beta V v) ≠ 0 :=
      mul_ne_zero (div_ne_zero hε hμ) (div_ne_zero one_ne_zero hb)
    unfold deflectE deflectM
    constructor
    · constructor
      · intro h
        have hh : Y = v / V * N := mul_left_cancel₀ hc (by
          simpa only [mul_assoc] using h)
        rw [hh]
        ring
      · intro h
        rw [h]
        ring
    · field_simp [hε, hμ, hb, hV]

/-- p. 921, rows 2–3: −d²y/dt² = v²/R = (ε/μ)(v/V)N√(1 − (v/V)²) and R. -/
theorem eq921Radius : Eq921Radius := by
  intro V v μ ε N a x y t₀ hv
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro h
    rw [h]
    simp only [beta, one_div, inv_inv, zero_sub]
    ring
  · intro hv0 hx hy hyy
    unfold curvRadius
    rw [hx, hy]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      Real.sqrt_sq hv0.le, zero_mul, sub_zero]
    field_simp [hv0.ne', hyy]
  · intro hv0 hε hμ hN hx hy hyy
    have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
    have hs : Real.sqrt (1 - (v / V) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (one_sub_sq_pos hv)).ne'
    unfold curvRadius
    rw [hx, hy]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      Real.sqrt_sq hv0.le, zero_mul, sub_zero]
    rw [hyy]
    simp only [beta, one_div, inv_inv, zero_sub]
    field_simp [hV, hv0.ne', hε, hμ, hN, hs]

/-- Unprinted: the Newtonian value μv²/2 is a lower bound for the kinetic energy of p. 920. -/
theorem energy_ge_newton : ∀ V v μ : ℝ, |v| < V → 0 ≤ μ → μ * v ^ 2 / 2 ≤ kineticEnergy V v μ := by
  intro V v μ hv hμ
  let s : ℝ := (v / V) ^ 2
  let r : ℝ := Real.sqrt (1 - s)
  have hs : 0 ≤ s := sq_nonneg _
  have hr : 0 < r := Real.sqrt_pos.mpr (one_sub_sq_pos hv)
  have hr2 : r ^ 2 = 1 - s := Real.sq_sqrt (one_sub_sq_pos hv).le
  have hr1 : r ≤ 1 := by
    nlinarith only [hr.le, hr2, hs]
  have hrs : r + s / 2 ≤ 1 := by
    nlinarith only [hr2, sq_nonneg (r - 1)]
  have hprod : (1 + s / 2) * r ≤ 1 := by
    nlinarith only [hrs, mul_nonneg hs (sub_nonneg.mpr hr1)]
  have hbound : s / 2 ≤ 1 / r - 1 := by
    have h := (le_div_iff₀ hr).2 hprod
    linarith only [h]
  have hscale : μ * v ^ 2 / 2 = μ * V ^ 2 * (s / 2) := by
    dsimp only [s]
    field_simp [(V_pos_of_abs_lt hv).ne']
  change μ * v ^ 2 / 2 ≤ μ * V ^ 2 * (1 / r - 1)
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hbound (mul_nonneg hμ (sq_nonneg V))

/-- Unprinted, p. 919 "bei anderer Definition der Kraft … andere Zahlen für die Massen": with the force taken in K,
ε(Y − (v/V)N) in place of εβ(Y − (v/V)N), the second equation of (A) reads μ/√(1 − (v/V)²) · y″ = ε(Y − (v/V)N): the
transverse mass would be μβ. -/
theorem transMass_K_force : ∀ V v μ ε a Y : ℝ, |v| < V → μ ≠ 0 →
    (a = ε / μ * (1 / beta V v) * Y ↔ μ / Real.sqrt (1 - (v / V) ^ 2) * a = ε * Y) := by
  intro V v μ ε a Y hv hμ
  have hs : Real.sqrt (1 - (v / V) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_sq_pos hv)).ne'
  simp only [beta, one_div, inv_inv]
  generalize Real.sqrt (1 - (v / V) ^ 2) = r at hs ⊢
  constructor
  · intro h
    rw [h]
    field_simp [hs, hμ]
  · intro h
    field_simp [hs, hμ] at h ⊢
    linear_combination h

/-- Unprinted: the uniform motion x = wt (y = z = 0) with w ≠ v is not at rest in k: any differentiable Ξ describing
it in k (Ξ(τ(t)) = ξ(t)) has Ξ′ ≠ 0 at every τ(t). The premise x′(t₀) = v of `Eq918Chain` is load-bearing. -/
theorem rest_needs_velocity : ∀ (V v w : ℝ) (Ξ H Z' : ℝ → ℝ) (t : ℝ), |v| < V → w ≠ v → Differentiable ℝ Ξ →
    KWorldline V v (fun s => w * s) (fun _ => 0) (fun _ => 0) Ξ H Z' →
    deriv Ξ (kTime V v (fun s => w * s) (fun _ => 0) (fun _ => 0) t) ≠ 0 := by
  intro V v w Ξ H Z' t hv hw hΞ hK
  have hτ : kTime V v (fun s => w * s) (fun _ => 0) (fun _ => 0) =
      fun s => beta V v * (s - v / V ^ 2 * (w * s)) := by
    funext s
    exact (kcoords V v (fun s => w * s) (fun _ => 0) (fun _ => 0) s).1
  have hξ : kXi V v (fun s => w * s) (fun _ => 0) (fun _ => 0) =
      fun s => beta V v * (w * s - v * s) := by
    funext s
    exact (kcoords V v (fun s => w * s) (fun _ => 0) (fun _ => 0) s).2.1
  have ht : HasDerivAt (kTime V v (fun s => w * s) (fun _ => 0) (fun _ => 0))
      (beta V v * (1 - v / V ^ 2 * w)) t := by
    rw [hτ]
    simpa only [mul_one, Pi.sub_apply, id_eq] using
      ((hasDerivAt_id t).sub
        (((hasDerivAt_id t).const_mul w).const_mul (v / V ^ 2))).const_mul (beta V v)
  have hx : HasDerivAt (kXi V v (fun s => w * s) (fun _ => 0) (fun _ => 0))
      (beta V v * (w - v)) t := by
    rw [hξ]
    simpa only [mul_one, Pi.sub_apply, id_eq] using
      (((hasDerivAt_id t).const_mul w).sub
        ((hasDerivAt_id t).const_mul v)).const_mul (beta V v)
  have heq : (Ξ ∘ kTime V v (fun s => w * s) (fun _ => 0) (fun _ => 0)) =
      kXi V v (fun s => w * s) (fun _ => 0) (fun _ => 0) := by
    funext s
    exact (hK s).1
  have hc := ((hΞ _).hasDerivAt.comp t ht)
  rw [heq] at hc
  have hd := hc.unique hx
  intro hzero
  rw [hzero, zero_mul] at hd
  exact (mul_ne_zero (beta_pos hv).ne' (sub_ne_zero.mpr hw)) hd.symm

/-- Unprinted: the k-coordinates of the uniform motion x = wt, y = z = 0 (p. 917's "mit der Geschwindigkeit v
parallelbewegten Koordinatensystem k" at w = v: ξ = 0). -/
theorem uniform_in_k : ∀ V v w t : ℝ,
    kTime V v (fun s => w * s) (fun _ => 0) (fun _ => 0) t = beta V v * (1 - v * w / V ^ 2) * t
    ∧ kXi V v (fun s => w * s) (fun _ => 0) (fun _ => 0) t = beta V v * (w - v) * t
    ∧ kEta V v (fun s => w * s) (fun _ => 0) (fun _ => 0) t = 0
    ∧ kZeta V v (fun s => w * s) (fun _ => 0) (fun _ => 0) t = 0 := by
  intro V v w t
  obtain ⟨ht, hx, hy, hz⟩ := kcoords V v (fun s => w * s) (fun _ => 0) (fun _ => 0) t
  refine ⟨ht.trans ?_, hx.trans ?_, hy, hz⟩ <;> ring

/-! ## The misprint as a control, the existence of Ξ, H, Z′, the conditional law (unprinted) -/

/-- The middle member of p. 920, row 1, as printed (∫₀^v β³v dv, without μ) is false as an identity with the right
member: at μ = 2, V = 1, v = 1/2 the integral is 2/√3 − 1 (`Eq920Energy` (ii) at μ = 1) and the right member is
2(2/√3 − 1). So the print's form is a misprint, not a normalization (the right member of the same display carries μ). -/
theorem energy_printed_false :
    ¬ ∀ (V μ v : ℝ), |v| < V → ∫ w in (0 : ℝ)..v, beta V w ^ 3 * w = kineticEnergy V v μ := by
  intro h
  have hv : |(1 / 2 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h1 := (eq920Energy 1 1).2.1 (1 / 2) hv
  have h2 := h 1 2 (1 / 2) hv
  simp only [one_mul] at h1
  rw [h1] at h2
  unfold kineticEnergy at h2
  have hs : Real.sqrt (1 - (1 / 2 / 1 : ℝ) ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  have hpos : 0 < Real.sqrt (1 - (1 / 2 / 1 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 1 < 1 / Real.sqrt (1 - (1 / 2 / 1 : ℝ) ^ 2) := by
    rw [lt_one_div one_pos hpos]; simpa using hs
  linarith

/-- Unprinted: functions Ξ, H, Z′ of the k-time with Ξ ∘ τ = ξ, H ∘ τ = η, Z′ ∘ τ = ζ exist for every differentiable
worldline with |x′| < V everywhere: τ is then strictly increasing (τ′ = β(1 − vx′/V²) > 0), so Ξ := ξ ∘ τ⁻¹ on its
range. `KWorldline` is thus a condition the motion can always meet, not a restriction on it; the differentiability of
these Ξ, H, Z′ (which `Eq918Chain` assumes) is not proved here. -/
theorem kworldline_exists (V v : ℝ) (x y z : ℝ → ℝ) (hv : |v| < V) (hx : Differentiable ℝ x)
    (hlt : ∀ t, |deriv x t| < V) : ∃ Ξ H Z' : ℝ → ℝ, KWorldline V v x y z Ξ H Z' := by
  have hV : 0 < V := V_pos_of_abs_lt hv
  have hτ : ∀ t, HasDerivAt (kTime V v x y z) (beta V v * (1 - v / V ^ 2 * deriv x t)) t := by
    intro t
    have hf : kTime V v x y z = fun t => beta V v * (t - v / V ^ 2 * x t) := by
      funext t; exact (kcoords V v x y z t).1
    rw [hf]
    simpa only [Pi.sub_apply, id_eq, mul_one] using
      ((hasDerivAt_id t).sub ((hx t).hasDerivAt.const_mul (v / V ^ 2))).const_mul (beta V v)
  have hmono : StrictMono (kTime V v x y z) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(hτ t).deriv]
    apply mul_pos (beta_pos hv)
    have h1 : |v| * |deriv x t| < V * V := by
      nlinarith [abs_nonneg v, abs_nonneg (deriv x t), hlt t, hv]
    have h2 : v * deriv x t < V ^ 2 := by
      have := le_abs_self (v * deriv x t)
      rw [abs_mul] at this
      nlinarith
    have h3 : v / V ^ 2 * deriv x t = v * deriv x t / V ^ 2 := by ring
    rw [h3, sub_pos, div_lt_one (pow_pos hV 2)]
    exact h2
  refine ⟨kXi V v x y z ∘ Function.invFun (kTime V v x y z), kEta V v x y z ∘ Function.invFun (kTime V v x y z),
    kZeta V v x y z ∘ Function.invFun (kTime V v x y z), ?_⟩
  intro t
  simp [Function.leftInverse_invFun hmono.injective t]

/-- The law of p. 917 as the print's conditional sentence ("Ruht das Elektron in einer bestimmten Epoche, so erfolgt in
dem nächsten Zeitteilchen die Bewegung des Elektrons nach den Gleichungen"): at every instant at which the electron is
at rest, the equations hold. This is the paper's premise about the electron, a predicate on the motion and the fields
(`Eq917Law` states the equations, not the conditional). -/
def ConditionalLaw (μ ε : ℝ) (E : Pt → Fin 6 → ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t₀ : ℝ, deriv x t₀ = 0 → deriv y t₀ = 0 → deriv z t₀ = 0 → RestLaw μ ε E x y z t₀

/-- Unprinted, "aus der oben gemachten Voraussetzung in Verbindung mit dem Relativitätsprinzip": if the conditional
law holds in k for the electron's k-description with the fields of k (the relativity principle applied to the premise),
then at an instant with x′ = v, y′ = z′ = 0 the electron is at rest in k (`Eq918Chain`: Ξ′ = H′ = Z′′ = 0 at τ₀), the
law of k applies at τ₀, and (A) follows (`Eq918A`). -/
theorem eqA_of_conditional_law : ∀ (V v μ ε : ℝ) (X Y Z L M N : Pt → ℝ) (x y z Ξ H Z' : ℝ → ℝ) (t₀ : ℝ),
    |v| < V → μ ≠ 0 → Twice x → Twice y → Twice z → Twice Ξ → Twice H → Twice Z' →
    KWorldline V v x y z Ξ H Z' → deriv x t₀ = v → deriv y t₀ = 0 → deriv z t₀ = 0 →
    ConditionalLaw μ ε (prime 1 V v X Y Z L M N) Ξ H Z' →
      deriv (deriv x) t₀ = ε / μ * (1 / beta V v ^ 3) * X (worldline x y z t₀)
      ∧ deriv (deriv y) t₀
          = ε / μ * (1 / beta V v) * (Y (worldline x y z t₀) - v / V * N (worldline x y z t₀))
      ∧ deriv (deriv z) t₀
          = ε / μ * (1 / beta V v) * (Z (worldline x y z t₀) + v / V * M (worldline x y z t₀)) := by
  intro V v μ ε X Y Z L M N x y z Ξ H Z' t₀ hv hμ hx hy hz hΞ hH hZ' hK hx' hy' hz' hL
  obtain ⟨-, -, h1, h2, h3, -, -, -⟩ := eq918Chain V v x y z Ξ H Z' t₀ hv hx hy hz hΞ hH hZ' hK hx' hy' hz'
  exact eq918A V v μ ε X Y Z L M N x y z Ξ H Z' t₀ hv hμ hx hy hz hΞ hH hZ' hK hx' hy' hz' (hL _ h1 h2 h3)

end Einstein1905.Elektrodynamik
