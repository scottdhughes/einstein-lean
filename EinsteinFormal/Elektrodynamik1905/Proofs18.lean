import EinsteinFormal.Elektrodynamik1905.Statements18
import EinsteinFormal.Elektrodynamik1905.Proofs16
import EinsteinFormal.Elektrodynamik1905.Proofs15
import EinsteinFormal.Elektrodynamik1905.Proofs13
import EinsteinFormal.Elektrodynamik1905.Proofs12
import EinsteinFormal.Nov1915.Proofs

/-!
# Proofs of the statements for § 9 of *Zur Elektrodynamik bewegter Körper* (1905)

Proves `EinsteinFormal.Elektrodynamik1905.Statements18`:
* p. 916, rows 1–7: `MaxwellLorentz` is the six printed rows and `rho` the printed ρ by definition;
* rows 14–16 and p. 917's "Additionstheorem" sentence: the three displays and the field `uk` by unfolding;
  u_ξ = `addVel V (−v) u_x` as a rational identity; the uniform motion (u_x t, u_y t, u_z t, t) of K maps under
  `lorentz V v` to (u_ξ τ, u_η τ, u_ζ τ, τ) with τ = β(1 − v u_x/V²) t, by `field_simp` with 1 − u_x v/V² ≠ 0;
* row 17: ∂X′/∂ξ + ∂Y′/∂η + ∂Z′/∂ζ by the chain rule of leg 15 (`pd_ink0`, `pd_mix_sub`, `pd_mix_add`, `pd_ink1`,
  `pd_ink2`) is β(1 − v u_x/V²)ρ + (βv/V)·(the X row of K), so the printed value holds where the X row holds; at
  u_x = v, ρ = βρ′ since β²(1 − (v/V)²) = 1 (`beta_sq_mul`);
* rows 8–13 (with 1/V in the magnetic rows): with ρ′ replaced by its value, u_ξ ρ′ = β(u_x − v)ρ, u_η ρ′ = u_y ρ,
  u_ζ ρ′ = u_z ρ (cancelling 1 − u_x v/V² ≠ 0), and each row is leg 15's combination of the rows of K at the
  corresponding point: the X′ row is β·(X row) (the remainder (βv/V)(∂X/∂x + ∂Y/∂y + ∂Z/∂z − ρ) vanishes since ρ is
  that sum), the L′ row β·(L row) + (βv/V)·(∂L/∂x + ∂M/∂y + ∂N/∂z), the other four their own row of K with
  β²(V² − v²) = V²;
* p. 917: the k-system with the velocity `uk V v u` is the same statement as a predicate, and the k-magnetic
  divergence is β·(∂L/∂x + ∂M/∂y + ∂N/∂z) + (βv/V)·(L row) (leg 15's `primed_divFree`);
* p. 917, the charge theorem: `kSpace V v t` is the affine map w ↦ diag(β, 1, 1) w + (−βvt, 0, 0); the K-region is its
  preimage, of volume |det|⁻¹ = √(1 − (v/V)²) times the volume of B (`MeasureTheory.Measure.addHaar_preimage_linearMap`,
  `LinearMap.det_toLin'`, `Matrix.det_fin_three`, translation invariance); the image of Lebesgue measure under the map
  is √(1 − (v/V)²) · Lebesgue measure (`map_linearMap_addHaar_eq_smul_addHaar`, `Measure.map_map`,
  `map_add_right_eq_self`), so the integral of βρ₀ ∘ kSpace over the preimage of B is β · √(1 − (v/V)²) · ∫_B ρ₀ = ∫_B
  ρ₀
  (`MeasureTheory.setIntegral_map`, `integral_smul_measure`); for the fields, the K-density at (w, t) is β ρ′ at the
  k-point (row 17 at u_x = v) = β ρ₀ (kSpace w), and the integral identity applies.
-/


namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd pd2 pd_const pd_neg pd_add pd_sub pd_const_mul pd_mul differentiableAt_pd pd2_comm)
open MeasureTheory

/-! ## p. 916, rows 1–7, 14–17: the predicate, the velocity, ρ′, and two witnesses (proved here) -/

/-! ### p. 916: the predicate and ρ, displayed -/

theorem eq916Maxwell : Eq916Maxwell := by
  intro V u X Y Z L M N
  exact ⟨Iff.rfl, fun _ => rfl⟩

/-- With ρ = 0 (the electric divergence vanishes) the six rows of p. 916 are § 6's six rows, whatever the velocity
field (unprinted). -/
theorem maxwellLorentz_of_divFree {V : ℝ} {u : Pt → Fin 3 → ℝ} {X Y Z L M N : Pt → ℝ}
    (hE : DivFree X Y Z) :
    MaxwellLorentz V u X Y Z L M N ↔ MaxwellHertz V X Y Z L M N := by
  have h0 : ∀ p, rho X Y Z p = 0 := hE
  constructor
  · intro h p
    have hp := h p
    simp only [h0 p, mul_zero, zero_add] at hp
    exact hp
  · intro h p
    have hp := h p
    simp only [h0 p, mul_zero, zero_add]
    exact hp

/-- The six rows of p. 916 do not contain the magnetic divergence: L = x, the other five fields 0, u = 0 satisfies
them (ρ = 0, every time derivative and every curl component 0) and has ∂L/∂x = 1. -/
theorem rows_not_divH (V : ℝ) :
    MaxwellLorentz V (fun _ => ![0, 0, 0]) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun p => p 0) (fun _ => 0)
        (fun _ => 0)
      ∧ ¬ DivFree (fun p => p 0) (fun _ => 0) (fun _ => 0) := by
  have hp (i : Fin 4) (p : Pt) : pd (fun q : Pt => q 0) i p = if i = 0 then 1 else 0 := by
    let c : Fin 4 → ℝ := Pi.single 0 1
    have hf : (fun q : Pt => q 0) = (fun q : Pt => (∑ j, c j * q j) + 0) := by
      funext q
      simp [c, Pi.single_apply, Finset.sum_ite_eq']
    rw [hf, pd_affine]
    simp [c, Pi.single_apply]
  constructor
  · intro p
    simp [rho, pd_const, hp]
  · intro h
    have h0 := h (fun _ : Fin 4 => 0)
    simp [pd_const, hp] at h0

/-! ### p. 916, rows 14–16, and p. 917: the velocity -/

theorem eq916Velocity : Eq916Velocity := by
  intro V v ux uy uz u q
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold uxi addVel
    ring
  · intro hv hden t
    have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
    have hb : beta V v ≠ 0 := (beta_pos hv).ne'
    have hden' : 1 - v * ux / V ^ 2 ≠ 0 := by rw [mul_comm]; exact hden
    have hD : V ^ 2 - ux * v ≠ 0 := by
      intro h
      apply hden
      field_simp
      linear_combination h
    have hD' : -(ux * v) + V ^ 2 ≠ 0 := by
      intro h
      apply hD
      linear_combination h
    funext i
    fin_cases i
    · simp [lorentz, lorPhi, ev, uxi]
      field_simp
    · simp [lorentz, lorPhi, ev, ueta]
      field_simp
    · simp [lorentz, lorPhi, ev, uzeta]
      field_simp
    · simp [lorentz, lorPhi, ev]
      ring

/-! ### p. 916, row 17: ρ′ -/

/-- Row 17 from the X row alone: for |v| < V, five differentiable fields X, Y, Z, M, N (L is not differentiated) and the
X row of p. 916 at the point p = `lorentz V (−v) q` of K, ρ′ at q is β(1 − v u_x(p)/V²) ρ(p). -/
theorem rho_of_xrow {V v : ℝ} (hv : |v| < V) (u : Pt → Fin 3 → ℝ) {X Y Z L M N : Pt → ℝ}
    (hX : Differentiable ℝ X) (hY : Differentiable ℝ Y) (hZ : Differentiable ℝ Z)
    (hM' : Differentiable ℝ M) (hN : Differentiable ℝ N) (q : Pt)
    (hx : 1 / V * (u (lorentz V (-v) q) 0 * rho X Y Z (lorentz V (-v) q) + pd X 3 (lorentz V (-v) q))
      = pd N 1 (lorentz V (-v) q) - pd M 2 (lorentz V (-v) q)) :
    rho6 (prime 1 V v X Y Z L M N) q
      = beta V v * (1 - v * u (lorentz V (-v) q) 0 / V ^ 2) * rho X Y Z (lorentz V (-v) q) := by
  have hXp := hX.differentiableAt (x := lorentz V (-v) q)
  have hYp := hY.differentiableAt (x := lorentz V (-v) q)
  have hZp := hZ.differentiableAt (x := lorentz V (-v) q)
  have hMp := hM'.differentiableAt (x := lorentz V (-v) q)
  have hNp := hN.differentiableAt (x := lorentz V (-v) q)
  have hf := (eq909Final V v X Y Z L M N hv).1
  have fX : (fun r => prime 1 V v X Y Z L M N r 0) = ink V v X := by
    funext r; exact (hf r).1
  have fY : (fun r => prime 1 V v X Y Z L M N r 1)
      = (fun r => beta V v * (ink V v Y r - v / V * ink V v N r)) := by
    funext r; exact (hf r).2.2.1
  have fZ : (fun r => prime 1 V v X Y Z L M N r 2)
      = (fun r => beta V v * (ink V v Z r + v / V * ink V v M r)) := by
    funext r; exact (hf r).2.2.2.2.1
  show pd (fun r => prime 1 V v X Y Z L M N r 0) 0 q + pd (fun r => prime 1 V v X Y Z L M N r 1) 1 q
    + pd (fun r => prime 1 V v X Y Z L M N r 2) 2 q = _
  rw [fX, fY, fZ, pd_ink0 X q hv hXp, pd_mix_sub q hYp hNp 1, pd_mix_add q hZp hMp 2,
    pd_ink1 Y q hv hYp, pd_ink1 N q hv hNp, pd_ink2 Z q hv hZp, pd_ink2 M q hv hMp]
  simp only [rho] at hx ⊢
  linear_combination (beta V v * v / V) * hx

theorem eq916Rho : Eq916Rho := by
  intro V v u X Y Z L M N hv hd hM q
  obtain ⟨hX, hY, hZ, _hL, hM', hN⟩ := hd
  have hXp := hX.differentiableAt (x := lorentz V (-v) q)
  have hYp := hY.differentiableAt (x := lorentz V (-v) q)
  have hZp := hZ.differentiableAt (x := lorentz V (-v) q)
  have hMp := hM'.differentiableAt (x := lorentz V (-v) q)
  have hNp := hN.differentiableAt (x := lorentz V (-v) q)
  have hf := (eq909Final V v X Y Z L M N hv).1
  have fX : (fun r => prime 1 V v X Y Z L M N r 0) = ink V v X := by
    funext r; exact (hf r).1
  have fY : (fun r => prime 1 V v X Y Z L M N r 1)
      = (fun r => beta V v * (ink V v Y r - v / V * ink V v N r)) := by
    funext r; exact (hf r).2.2.1
  have fZ : (fun r => prime 1 V v X Y Z L M N r 2)
      = (fun r => beta V v * (ink V v Z r + v / V * ink V v M r)) := by
    funext r; exact (hf r).2.2.2.2.1
  have key : rho6 (prime 1 V v X Y Z L M N) q
      = beta V v * (1 - v * u (lorentz V (-v) q) 0 / V ^ 2) * rho X Y Z (lorentz V (-v) q) := by
    show pd (fun r => prime 1 V v X Y Z L M N r 0) 0 q + pd (fun r => prime 1 V v X Y Z L M N r 1) 1 q
      + pd (fun r => prime 1 V v X Y Z L M N r 2) 2 q = _
    rw [fX, fY, fZ, pd_ink0 X q hv hXp, pd_mix_sub q hYp hNp 1, pd_mix_add q hZp hMp 2,
      pd_ink1 Y q hv hYp, pd_ink1 N q hv hNp, pd_ink2 Z q hv hZp, pd_ink2 M q hv hMp]
    have k := (hM (lorentz V (-v) q)).1
    simp only [rho] at k ⊢
    linear_combination (beta V v * v / V) * k
  refine ⟨rfl, key, ?_⟩
  intro hu
  rw [key, hu]
  have hb := beta_sq_mul hv
  have h1 : beta V v * (beta V v * (1 - v * v / V ^ 2)) = 1 := by
    have e : v * v / V ^ 2 = (v / V) ^ 2 := by ring
    rw [e]
    linear_combination hb
  linear_combination (-(rho X Y Z (lorentz V (-v) q))) * h1

/-! ## p. 916, rows 8–13, and p. 917, "dem Relativitätsprinzip entspricht" -/

/-! ### Rows 8–13 and p. 917 (to prove) -/

theorem eq916Transformed : Eq916Transformed := by
  intro V v u X Y Z L M N hv hd hM hH hden q
  let p := lorentz V (-v) q
  have hr := (eq916Rho V v u X Y Z L M N hv hd hM q).2.1
  change rho6 (prime 1 V v X Y Z L M N) q =
    beta V v * (1 - v * u p 0 / V ^ 2) * rho X Y Z p at hr
  rw [mul_comm v (u p 0)] at hr
  have hd0 := hden p
  have hbne : beta V v ≠ 0 := (beta_pos hv).ne'
  have hξρ : uk V v u q 0 * rho6 (prime 1 V v X Y Z L M N) q =
      beta V v * (u p 0 - v) * rho X Y Z p := by
    change uxi V v (u p 0) * rho6 (prime 1 V v X Y Z L M N) q = _
    rw [hr]
    unfold uxi
    calc
      (u p 0 - v) / (1 - u p 0 * v / V ^ 2) *
          (beta V v * (1 - u p 0 * v / V ^ 2) * rho X Y Z p) =
        ((u p 0 - v) / (1 - u p 0 * v / V ^ 2) * (1 - u p 0 * v / V ^ 2)) *
          (beta V v * rho X Y Z p) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hd0]; ring
  have hηρ : uk V v u q 1 * rho6 (prime 1 V v X Y Z L M N) q =
      u p 1 * rho X Y Z p := by
    change ueta V v (u p 0) (u p 1) * rho6 (prime 1 V v X Y Z L M N) q = _
    rw [hr]
    unfold ueta
    rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hbne hd0)]
  have hζρ : uk V v u q 2 * rho6 (prime 1 V v X Y Z L M N) q =
      u p 2 * rho X Y Z p := by
    change uzeta V v (u p 0) (u p 2) * rho6 (prime 1 V v X Y Z L M N) q = _
    rw [hr]
    unfold uzeta
    rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hbne hd0)]
  rw [hξρ, hηρ, hζρ]
  obtain ⟨hX, hY, hZ, hL, hM', hN⟩ := hd
  have hXp := hX.differentiableAt (x := p)
  have hYp := hY.differentiableAt (x := p)
  have hZp := hZ.differentiableAt (x := p)
  have hLp := hL.differentiableAt (x := p)
  have hMp := hM'.differentiableAt (x := p)
  have hNp := hN.differentiableAt (x := p)
  have hf := (eq909Final V v X Y Z L M N hv).1
  have fX : (fun r => prime 1 V v X Y Z L M N r 0) = ink V v X := by
    funext r; exact (hf r).1
  have fL : (fun r => prime 1 V v X Y Z L M N r 3) = ink V v L := by
    funext r; exact (hf r).2.1
  have fY : (fun r => prime 1 V v X Y Z L M N r 1) =
      (fun r => beta V v * (ink V v Y r - v / V * ink V v N r)) := by
    funext r; exact (hf r).2.2.1
  have fM : (fun r => prime 1 V v X Y Z L M N r 4) =
      (fun r => beta V v * (ink V v M r + v / V * ink V v Z r)) := by
    funext r; exact (hf r).2.2.2.1
  have fZ : (fun r => prime 1 V v X Y Z L M N r 2) =
      (fun r => beta V v * (ink V v Z r + v / V * ink V v M r)) := by
    funext r; exact (hf r).2.2.2.2.1
  have fN : (fun r => prime 1 V v X Y Z L M N r 5) =
      (fun r => beta V v * (ink V v N r - v / V * ink V v Y r)) := by
    funext r; exact (hf r).2.2.2.2.2
  rw [fX, fL, fY, fM, fZ, fN]
  have dYN (c : Fin 4) := pd_mix_sub q hYp hNp c
  have dNY (c : Fin 4) := pd_mix_sub q hNp hYp c
  have dZM (c : Fin 4) := pd_mix_add q hZp hMp c
  have dMZ (c : Fin 4) := pd_mix_add q hMp hZp c
  simp only [dYN, dNY, dZM, dMZ]
  simp only [pd_ink1 X q hv hXp,
    pd_ink2 X q hv hXp, pd_ink3 X q hv hXp,
    pd_ink0 Y q hv hYp, pd_ink1 Y q hv hYp,
    pd_ink2 Y q hv hYp, pd_ink3 Y q hv hYp,
    pd_ink0 Z q hv hZp, pd_ink1 Z q hv hZp,
    pd_ink2 Z q hv hZp, pd_ink3 Z q hv hZp,
    pd_ink1 L q hv hLp,
    pd_ink2 L q hv hLp, pd_ink3 L q hv hLp,
    pd_ink0 M q hv hMp, pd_ink1 M q hv hMp,
    pd_ink2 M q hv hMp, pd_ink3 M q hv hMp,
    pd_ink0 N q hv hNp, pd_ink1 N q hv hNp,
    pd_ink2 N q hv hNp, pd_ink3 N q hv hNp]
  have k := hM p
  have b := hH p
  simp only [rho] at k ⊢
  dsimp only [p] at k b ⊢
  have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  have hD : V ^ 2 - v ^ 2 ≠ 0 := (sq_sub_sq_pos hv).ne'
  have hb : beta V v ^ 2 * (V ^ 2 - v ^ 2) = V ^ 2 := by
    rw [beta_sq hv]
    field_simp
  have kY := k.2.2.1
  have kM := k.2.2.2.1
  have kZ := k.2.2.2.2.1
  have kN := k.2.2.2.2.2
  field_simp [hV] at kY kM kZ kN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (beta V v) * k.1
  · linear_combination (beta V v) * k.2.1 + (beta V v * v / V) * b
  · field_simp [hV]
    linear_combination V ^ 2 * kY + (pd Y 3 p + V * pd N 0 p) * hb
  · field_simp [hV]
    linear_combination V ^ 2 * kM + (pd M 3 p - V * pd Z 0 p) * hb
  · field_simp [hV]
    linear_combination V ^ 2 * kZ + (pd Z 3 p - V * pd M 0 p) * hb
  · field_simp [hV]
    linear_combination V ^ 2 * kN + (pd N 3 p + V * pd Y 0 p) * hb

theorem eq917Relativity : Eq917Relativity := by
  intro V v u X Y Z L M N hv hd hM hH
  refine ⟨fun hden => ?_, ?_⟩
  · intro q
    exact eq916Transformed V v u X Y Z L M N hv hd hM hH hden q
  · have hf := (eq909Final V v X Y Z L M N hv).1
    have fL : (fun r => prime 1 V v X Y Z L M N r 3) = ink V v L := by
      funext r; exact (hf r).2.1
    have fM : (fun r => prime 1 V v X Y Z L M N r 4) =
        (fun r => beta V v * (ink V v M r + v / V * ink V v Z r)) := by
      funext r; exact (hf r).2.2.2.1
    have fN : (fun r => prime 1 V v X Y Z L M N r 5) =
        (fun r => beta V v * (ink V v N r - v / V * ink V v Y r)) := by
      funext r; exact (hf r).2.2.2.2.2
    rw [fL, fM, fN]
    obtain ⟨_hX, hY, hZ, hL, hM', hN⟩ := hd
    intro q
    let p := lorentz V (-v) q
    have hLp := hL.differentiableAt (x := p)
    have hYp := hY.differentiableAt (x := p)
    have hZp := hZ.differentiableAt (x := p)
    have hMp := hM'.differentiableAt (x := p)
    have hNp := hN.differentiableAt (x := p)
    rw [pd_ink0 L q hv hLp, pd_mix_add q hMp hZp 1,
      pd_mix_sub q hNp hYp 2, pd_ink1 M q hv hMp,
      pd_ink1 Z q hv hZp, pd_ink2 N q hv hNp,
      pd_ink2 Y q hv hYp]
    have k := (hM p).2.1
    have b := hH p
    dsimp only [p] at k b
    linear_combination beta V v * b + (beta V v * v / V) * k

/-! ## p. 917, the charge theorem -/

/-! ### The charge theorem (to prove) -/

theorem eq917Charge : Eq917Charge := by
  intro V v hv
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![beta V v, 0, 0; 0, 1, 0; 0, 0, 1]
  let c (t : ℝ) : Fin 3 → ℝ := ![-(beta V v * v * t), 0, 0]
  have hdet : LinearMap.det (Matrix.toLin' M) = beta V v := by
    rw [LinearMap.det_toLin']
    dsimp [M]
    rw [Matrix.det_fin_three]
    simp
  have hdet0 : LinearMap.det (Matrix.toLin' M) ≠ 0 := by
    rw [hdet]
    exact (beta_pos hv).ne'
  have hscale : |(beta V v)⁻¹| = Real.sqrt (1 - (v / V) ^ 2) := by
    simp only [beta, one_div, inv_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hk (t : ℝ) : kSpace V v t = fun w => Matrix.toLin' M w + c t := by
    funext w i
    fin_cases i <;>
      simp [kSpace, lorentz, lorPhi, ev, Matrix.toLin'_apply,
        dotProduct, Fin.sum_univ_three, M, c]
    ring
  have hlin : Measurable (Matrix.toLin' M) :=
    (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  have hkm (t : ℝ) : Measurable (kSpace V v t) := by
    rw [hk]
    exact hlin.add measurable_const
  have hmap (t : ℝ) : Measure.map (kSpace V v t) volume =
      ENNReal.ofReal (Real.sqrt (1 - (v / V) ^ 2)) • volume := by
    rw [hk]
    change Measure.map ((fun y => y + c t) ∘ Matrix.toLin' M) volume = _
    rw [← Measure.map_map (measurable_add_const (c t)) hlin,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet0,
      hdet, hscale, Measure.map_smul _ (measurable_add_const (c t)).aemeasurable,
      map_add_right_eq_self volume (c t)]
  have hcharge (B : Set (Fin 3 → ℝ)) (ρ₀ : (Fin 3 → ℝ) → ℝ) (t : ℝ)
      (hB : MeasurableSet B) (hρ : Measurable ρ₀) :
      chargeIn (fun w => beta V v * ρ₀ (kSpace V v t w)) (regionK V v B t) =
        chargeIn ρ₀ B := by
    have hb : beta V v * Real.sqrt (1 - (v / V) ^ 2) = 1 := by
      exact one_div_mul_cancel (Real.sqrt_pos.mpr (one_sub_sq_pos hv)).ne'
    unfold chargeIn regionK
    rw [integral_const_mul,
      ← setIntegral_map hB hρ.aestronglyMeasurable (hkm t).aemeasurable,
      hmap, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul,
      ← mul_assoc (beta V v), hb, one_mul]
  refine ⟨?_, ?_, hcharge, ?_⟩
  · intro t w
    funext i
    fin_cases i <;> simp [kSpace, lorentz, lorPhi, ev]
  · intro B t
    have hpre : regionK V v B t =
        Matrix.toLin' M ⁻¹' ((fun y => y + c t) ⁻¹' B) := by
      rw [regionK, hk]
      rfl
    rw [hpre, Measure.addHaar_preimage_linearMap (μ := volume) hdet0,
      hdet, hscale, measure_preimage_add_right volume (c t) B]
  · intro u X Y Z L N P ρ₀ B t hd hM hu hρ' hB hρ
    have hdensity : (fun w => rho X Y Z (ev (w 0) (w 1) (w 2) t)) =
        (fun w => beta V v * ρ₀ (kSpace V v t w)) := by
      funext w
      let q := lorentz V v (ev (w 0) (w 1) (w 2) t)
      have hinv : lorentz V (-v) q = ev (w 0) (w 1) (w 2) t :=
        (eq902Final V v (w 0) (w 1) (w 2) t hv).2.2.2.2.2.2
      have hr := (eq916Rho V v u X Y Z L N P hv hd hM q).2.2
      rw [hinv] at hr
      rw [hr (hu _), hρ' q]
      rfl
    rw [hdensity]
    exact hcharge B ρ₀ t hB hρ

/-! ## Unprinted: the witnesses, the inverse velocity rule, the continuity equation -/

/-! ### To prove -/

lemma pd_proj_mul (a : ℝ) (j i : Fin 4) (p : Pt) :
    pd (fun q : Pt => a * q j) i p = if i = j then a else 0 := by
  let c : Fin 4 → ℝ := Pi.single j a
  have hf : (fun q : Pt => a * q j) =
      (fun q : Pt => (∑ k, c k * q k) + 0) := by
    funext q
    simp [c, Pi.single_apply, Finset.sum_ite_eq']
  rw [hf, pd_affine]
  simp [c, Pi.single_apply]

lemma pd_proj (j i : Fin 4) (p : Pt) :
    pd (fun q : Pt => q j) i p = if i = j then 1 else 0 := by
  simpa only [one_mul] using pd_proj_mul 1 j i p

/-- For the field L = x, the other five fields 0 (which satisfies the six rows of p. 916 with u = 0 and has
∂L/∂x = 1), the L′ row of the transformed system fails for v ≠ 0: (1/V) ∂L′/∂τ = βv/V ≠ 0 = ∂Y′/∂ζ − ∂Z′/∂η at every
point q of k. The premise ∂L/∂x + ∂M/∂y + ∂N/∂z = 0 of `Eq916Transformed` is load-bearing. -/
theorem transformed_needs_divH {V v : ℝ} (hv : |v| < V) (hv0 : v ≠ 0) (q : Pt) :
    ¬ (1 / V * pd (fun r => prime 1 V v (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun p => p 0) (fun _ => 0)
            (fun _ => 0) r 3) 3 q
        = pd (fun r => prime 1 V v (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun p => p 0) (fun _ => 0)
            (fun _ => 0) r 1) 2 q
          - pd (fun r => prime 1 V v (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun p => p 0) (fun _ => 0)
            (fun _ => 0) r 2) 1 q) := by
  have hf := (eq909Final V v (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun p => p 0) (fun _ => 0) (fun _ => 0) hv).1
  have fL : (fun r => prime 1 V v (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun p => p 0) (fun _ => 0) (fun _ => 0) r 3) = ink V v (fun p => p 0) := by
    funext r
    exact (hf r).2.1
  have fY : (fun r => prime 1 V v (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun p => p 0) (fun _ => 0) (fun _ => 0) r 1) = (fun _ => 0) := by
    funext r
    simpa [ink] using (hf r).2.2.1
  have fZ : (fun r => prime 1 V v (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun p => p 0) (fun _ => 0) (fun _ => 0) r 2) = (fun _ => 0) := by
    funext r
    simpa [ink] using (hf r).2.2.2.2.1
  rw [fL, fY, fZ, pd_ink3 _ q hv (by fun_prop)]
  simpa [pd_proj, pd_const] using
    mul_ne_zero (div_ne_zero one_ne_zero (V_pos_of_abs_lt hv).ne')
      (mul_ne_zero (beta_pos hv).ne' hv0)

/-- The printed M′ row of p. 916 (without the factor 1/V) is false under the hypotheses of `Eq916Transformed`: at
v = 0 (where k = K and the fields of k are the fields of K) for the plane wave of p. 910 with V = 2, ω = 1, wave
normal (1, 0, 0), E₀ = (0, 0, 1), H₀ = (0, −1, 0) and u = 0, at the origin ∂M′/∂τ = −1 while
∂Z′/∂ξ − ∂X′/∂ζ = −1/2 (the row with 1/V holds: −1/2 = −1/2). -/
theorem printed_magnetic_rows_false :
    ∃ (V v : ℝ) (u : Pt → Fin 3 → ℝ) (X Y Z L M N : Pt → ℝ) (q : Pt),
      |v| < V ∧ Differentiable6 X Y Z L M N ∧ MaxwellLorentz V u X Y Z L M N ∧ DivFree L M N
      ∧ (∀ p : Pt, 1 - u p 0 * v / V ^ 2 ≠ 0)
      ∧ pd (fun r => prime 1 V v X Y Z L M N r 4) 3 q
        ≠ pd (fun r => prime 1 V v X Y Z L M N r 2) 0 q - pd (fun r => prime 1 V v X Y Z L M N r 0) 2 q := by
  let A : Fin 6 → ℝ := ![0, 0, 1, 0, -1, 0]
  let E := planeWave A 1 1 0 0 2
  have hT : Transverse A 1 0 0 := by norm_num [Transverse, A]
  have hs := ((eq910Wave 2 1 1 0 0 A).2 (by norm_num) (by norm_num)
    (by norm_num [IsDirection])).mpr hT
  have hid : prime 1 2 0 (fun p => E p 0) (fun p => E p 1) (fun p => E p 2)
      (fun p => E p 3) (fun p => E p 4) (fun p => E p 5) = E := by
    have hzero (r : Pt) : lorentz 2 0 r = r :=
      (eq906Group 2 0 0 (by norm_num) (by norm_num)).2.2 r
    funext r i
    fin_cases i <;> simp [prime, prime6, fieldT, vals, hzero, beta]
  refine ⟨2, 0, (fun _ => ![0, 0, 0]),
    (fun p => E p 0), (fun p => E p 1), (fun p => E p 2),
    (fun p => E p 3), (fun p => E p 4), (fun p => E p 5), (fun _ => 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · exact ⟨planeWave_differentiable A 1 1 0 0 2 0,
      planeWave_differentiable A 1 1 0 0 2 1, planeWave_differentiable A 1 1 0 0 2 2,
      planeWave_differentiable A 1 1 0 0 2 3, planeWave_differentiable A 1 1 0 0 2 4,
      planeWave_differentiable A 1 1 0 0 2 5⟩
  · exact (maxwellLorentz_of_divFree hs.2.1).mpr hs.1
  · exact hs.2.2
  · intro p
    norm_num
  · rw [hid]
    norm_num [E, pd_planeWave, phase, A]

/-- The hypotheses of the leg are consistent with ρ ≠ 0: for |v| < V, the field X = x, N = (v/V) y, Y = Z = L = M = 0
with the velocity u = (v, 0, 0) satisfies the six rows of p. 916 with ρ = 1, has ∂L/∂x + ∂M/∂y + ∂N/∂z = 0 and
1 − u_x v/V² = 1 − (v/V)² ≠ 0, and its six fields are differentiable. -/
theorem maxwellLorentz_satisfiable {V v : ℝ} (hv : |v| < V) :
    MaxwellLorentz V (fun _ => ![v, 0, 0]) (fun p => p 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun p => v / V * p 1)
      ∧ DivFree (fun _ => 0) (fun _ => 0) (fun p => v / V * p 1)
      ∧ 1 - v * v / V ^ 2 ≠ 0
      ∧ Differentiable6 (fun p => p 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun p => v / V * p 1)
      ∧ ∀ p : Pt, rho (fun p => p 0) (fun _ => 0) (fun _ => 0) p = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    simp [rho, pd_const, pd_proj, pd_proj_mul, div_eq_mul_inv, mul_comm]
  · intro p
    simp [pd_const, pd_proj_mul]
  · have h : (v / V) ^ 2 = v * v / V ^ 2 := by ring
    simpa only [h] using (one_sub_sq_pos hv).ne'
  · exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
  · intro p
    simp [rho, pd_const, pd_proj]

/-- The rule of rows 14–16 at −v undoes the rule at v: for |v| < V and 1 − u_x v/V² ≠ 0 at every event,
`uk V (−v) (uk V v u) = u` (the −v fractions' denominators are 1 + u_ξ v/V² = (1 − (v/V)²)/(1 − u_x v/V²) ≠ 0). -/
theorem uk_inverse {V v : ℝ} (hv : |v| < V) (u : Pt → Fin 3 → ℝ)
    (hden : ∀ p : Pt, 1 - u p 0 * v / V ^ 2 ≠ 0) :
    uk V (-v) (uk V v u) = u := by
  have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  have hS : 1 - (v / V) ^ 2 ≠ 0 := (one_sub_sq_pos hv).ne'
  have hDV (a : ℝ) (hD : 1 - a * v / V ^ 2 ≠ 0) : V ^ 2 - a * v ≠ 0 := by
    intro h
    apply hD
    rw [← sub_eq_zero.mp h, div_self (pow_ne_zero 2 hV), sub_self]
  have hD' (a : ℝ) (hD : 1 - a * v / V ^ 2 ≠ 0) :
      1 - uxi V v a * (-v) / V ^ 2 =
        (1 - (v / V) ^ 2) / (1 - a * v / V ^ 2) := by
    unfold uxi
    field_simp [hV, hD, hDV a hD]
    ring
  have hx (a : ℝ) (hD : 1 - a * v / V ^ 2 ≠ 0) :
      uxi V (-v) (uxi V v a) = a := by
    change (uxi V v a - -v) / (1 - uxi V v a * (-v) / V ^ 2) = a
    rw [hD' a hD]
    apply (div_eq_iff (div_ne_zero hS hD)).mpr
    unfold uxi
    field_simp [hV, hD, hDV a hD]
    ring
  have hscale (a : ℝ) (hD : 1 - a * v / V ^ 2 ≠ 0) :
      (beta V v * (1 - a * v / V ^ 2)) *
        (beta V (-v) * (1 - uxi V v a * (-v) / V ^ 2)) = 1 := by
    rw [beta_neg, hD' a hD]
    calc
      _ = beta V v ^ 2 * (1 - (v / V) ^ 2) := by
        field_simp [hV, hD, hDV a hD]
      _ = 1 := beta_sq_mul hv
  have hy (a b : ℝ) (hD : 1 - a * v / V ^ 2 ≠ 0) :
      ueta V (-v) (uxi V v a) (ueta V v a b) = b := by
    change (b / (beta V v * (1 - a * v / V ^ 2))) /
      (beta V (-v) * (1 - uxi V v a * (-v) / V ^ 2)) = b
    rw [div_div, hscale a hD, div_one]
  funext p i
  have hpoint : lorentz V (-v) (lorentz V v p) = p := by
    have hp : ev (p 0) (p 1) (p 2) (p 3) = p := by
      funext j
      fin_cases j <;> simp [ev]
    simpa only [hp] using
      (eq902Final V v (p 0) (p 1) (p 2) (p 3) hv).2.2.2.2.2.2
  fin_cases i <;> simp only [uk, neg_neg, Matrix.cons_val, hpoint]
  · exact hx (u p 0) (hden p)
  · exact hy (u p 0) (u p 1) (hden p)
  · exact hy (u p 0) (u p 2) (hden p)

/-- Conservation of charge in K (unprinted): for twice continuously differentiable fields, a differentiable velocity
field and V ≠ 0, the three electric rows of p. 916 give ∂ρ/∂t + ∂(u_x ρ)/∂x + ∂(u_y ρ)/∂y + ∂(u_z ρ)/∂z = 0 at every
point (∂/∂x, ∂/∂y, ∂/∂z of the three rows, added: the curl terms cancel by Schwarz, and ∂/∂x of ∂X/∂t is ∂/∂t of
∂X/∂x likewise). -/
theorem continuity {V : ℝ} (hV : V ≠ 0) {u : Pt → Fin 3 → ℝ} {X Y Z L M N : Pt → ℝ}
    (h2 : ContDiff ℝ 2 X ∧ ContDiff ℝ 2 Y ∧ ContDiff ℝ 2 Z ∧ ContDiff ℝ 2 L ∧ ContDiff ℝ 2 M ∧ ContDiff ℝ 2 N)
    (hu : ∀ i : Fin 3, Differentiable ℝ (fun p => u p i)) (hM : MaxwellLorentz V u X Y Z L M N) (p : Pt) :
    pd (rho X Y Z) 3 p + pd (fun r => u r 0 * rho X Y Z r) 0 p + pd (fun r => u r 1 * rho X Y Z r) 1 p
      + pd (fun r => u r 2 * rho X Y Z r) 2 p = 0 := by
  rcases h2 with ⟨hfX, hfY, hfZ, hfL, hfM, hfN⟩
  have d (F : Pt → ℝ) (hF : ContDiff ℝ 2 F) (i : Fin 4) :
      DifferentiableAt ℝ (pd F i) p := differentiableAt_pd hF.contDiffAt i
  have hrho : DifferentiableAt ℝ (rho X Y Z) p :=
    ((d X hfX 0).add (d Y hfY 1)).add (d Z hfZ 2)
  have hJ (i : Fin 3) : DifferentiableAt ℝ (fun r => u r i * rho X Y Z r) p :=
    (hu i p).mul hrho
  have hX : (fun r => 1 / V * (u r 0 * rho X Y Z r + pd X 3 r)) =
      (fun r => pd N 1 r - pd M 2 r) := funext fun r => (hM r).1
  have hY : (fun r => 1 / V * (u r 1 * rho X Y Z r + pd Y 3 r)) =
      (fun r => pd L 2 r - pd N 0 r) := funext fun r => (hM r).2.2.1
  have hZ : (fun r => 1 / V * (u r 2 * rho X Y Z r + pd Z 3 r)) =
      (fun r => pd M 0 r - pd L 1 r) := funext fun r => (hM r).2.2.2.2.1
  have eX := congrArg (fun f => pd f 0 p) hX
  have eY := congrArg (fun f => pd f 1 p) hY
  have eZ := congrArg (fun f => pd f 2 p) hZ
  rw [pd_const_mul (f := fun r => u r 0 * rho X Y Z r + pd X 3 r)
      ((hJ 0).add (d X hfX 3)), pd_add (hJ 0) (d X hfX 3),
    pd_sub (d N hfN 1) (d M hfM 2)] at eX
  rw [pd_const_mul (f := fun r => u r 1 * rho X Y Z r + pd Y 3 r)
      ((hJ 1).add (d Y hfY 3)), pd_add (hJ 1) (d Y hfY 3),
    pd_sub (d L hfL 2) (d N hfN 0)] at eY
  rw [pd_const_mul (f := fun r => u r 2 * rho X Y Z r + pd Z 3 r)
      ((hJ 2).add (d Z hfZ 3)), pd_add (hJ 2) (d Z hfZ 3),
    pd_sub (d M hfM 0) (d L hfL 1)] at eZ
  have sX : pd (pd X 3) 0 p = pd (pd X 0) 3 p := pd2_comm hfX.contDiffAt 3 0
  have sY : pd (pd Y 3) 1 p = pd (pd Y 1) 3 p := pd2_comm hfY.contDiffAt 3 1
  have sZ : pd (pd Z 3) 2 p = pd (pd Z 2) 3 p := pd2_comm hfZ.contDiffAt 3 2
  have sN : pd (pd N 1) 0 p = pd (pd N 0) 1 p := pd2_comm hfN.contDiffAt 1 0
  have sM : pd (pd M 2) 0 p = pd (pd M 0) 2 p := pd2_comm hfM.contDiffAt 2 0
  have sL : pd (pd L 2) 1 p = pd (pd L 1) 2 p := pd2_comm hfL.contDiffAt 2 1
  rw [sX, sN, sM] at eX
  rw [sY, sL] at eY
  rw [sZ] at eZ
  have hrhot : pd (rho X Y Z) 3 p =
      pd (pd X 0) 3 p + pd (pd Y 1) 3 p + pd (pd Z 2) 3 p := by
    unfold rho
    rw [pd_add (f := fun r => pd X 0 r + pd Y 1 r)
        ((d X hfX 0).add (d Y hfY 1)) (d Z hfZ 2),
      pd_add (d X hfX 0) (d Y hfY 1)]
  rw [hrhot]
  field_simp [hV] at eX eY eZ
  linear_combination eX + eY + eZ

/-! ## Unprinted -/

/-- The denominators of the rule of rows 14–16 at −v applied to `uk V v u`: 1 + u_ξ v/V² =
(1 − (v/V)²)/(1 − u_x v/V²) ≠ 0 at every point (the hypothesis `hden` of `Eq916Transformed` for the inverse
transformation). -/
theorem uk_den_neg {V v : ℝ} (hv : |v| < V) (u : Pt → Fin 3 → ℝ)
    (hden : ∀ p : Pt, 1 - u p 0 * v / V ^ 2 ≠ 0) (p : Pt) :
    1 - uk V v u p 0 * (-v) / V ^ 2 ≠ 0 := by
  have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  have hS : 1 - (v / V) ^ 2 ≠ 0 := (one_sub_sq_pos hv).ne'
  have hD := hden (lorentz V (-v) p)
  show 1 - uxi V v (u (lorentz V (-v) p) 0) * (-v) / V ^ 2 ≠ 0
  generalize u (lorentz V (-v) p) 0 = a at hD ⊢
  have hDV : V ^ 2 - a * v ≠ 0 := by
    intro h
    apply hD
    rw [← sub_eq_zero.mp h, div_self (pow_ne_zero 2 hV), sub_self]
  have hD' : 1 - uxi V v a * (-v) / V ^ 2 = (1 - (v / V) ^ 2) / (1 - a * v / V ^ 2) := by
    unfold uxi
    field_simp [hV, hD, hDV]
    ring
  rw [hD']
  exact div_ne_zero hS hD

/-- "Entspricht" read the other way (p. 917, unprinted): for |v| < V, six differentiable fields of K and a velocity
field u with 1 − u_x v/V² ≠ 0 at every event, if the fields of k (`prime 1 V v …`) with the velocity `uk V v u`
satisfy the six rows of p. 916 in k and the magnetic divergence of k vanishes, then the fields of K with u satisfy
the six rows in K and ∂L/∂x + ∂M/∂y + ∂N/∂z = 0: `Eq917Relativity` at −v, with `prime6_inverse` (leg 15) and
`uk_inverse`. -/
theorem transformed_converse18 {V v : ℝ} (hv : |v| < V) (u : Pt → Fin 3 → ℝ) {X Y Z L M N : Pt → ℝ}
    (hd : Differentiable6 X Y Z L M N) (hden : ∀ p : Pt, 1 - u p 0 * v / V ^ 2 ≠ 0)
    (hk : MaxwellLorentz6 V (uk V v u) (prime 1 V v X Y Z L M N))
    (hH : DivFree (fun q => prime 1 V v X Y Z L M N q 3) (fun q => prime 1 V v X Y Z L M N q 4)
      (fun q => prime 1 V v X Y Z L M N q 5)) :
    MaxwellLorentz V u X Y Z L M N ∧ DivFree L M N := by
  have hv' : |-v| < V := by simpa using hv
  have hdv : ∀ j : Fin 6, Differentiable ℝ (fun q => vals X Y Z L M N q j) := by
    obtain ⟨hX, hY, hZ, hL, hM, hN⟩ := hd
    intro j
    fin_cases j
    · exact hX
    · exact hY
    · exact hZ
    · exact hL
    · exact hM
    · exact hN
  have hdE : ∀ i, Differentiable ℝ (fun q => prime 1 V v X Y Z L M N q i) := fun i =>
    prime6_differentiable (vals X Y Z L M N) hdv i
  have he : vals (fun q => prime 1 V v X Y Z L M N q 0) (fun q => prime 1 V v X Y Z L M N q 1)
      (fun q => prime 1 V v X Y Z L M N q 2) (fun q => prime 1 V v X Y Z L M N q 3)
      (fun q => prime 1 V v X Y Z L M N q 4) (fun q => prime 1 V v X Y Z L M N q 5)
      = prime 1 V v X Y Z L M N := by
    funext q i
    fin_cases i <;> simp [vals]
  have hinv : prime 1 V (-v) (fun q => prime 1 V v X Y Z L M N q 0) (fun q => prime 1 V v X Y Z L M N q 1)
      (fun q => prime 1 V v X Y Z L M N q 2) (fun q => prime 1 V v X Y Z L M N q 3)
      (fun q => prime 1 V v X Y Z L M N q 4) (fun q => prime 1 V v X Y Z L M N q 5)
      = vals X Y Z L M N := by
    show prime6 1 V (-v) (vals _ _ _ _ _ _) = _
    rw [he]
    exact prime6_inverse hv (vals X Y Z L M N)
  have hu : uk V (-v) (uk V v u) = u := uk_inverse hv u hden
  have hout := eq917Relativity V (-v) (uk V v u) (fun q => prime 1 V v X Y Z L M N q 0)
    (fun q => prime 1 V v X Y Z L M N q 1) (fun q => prime 1 V v X Y Z L M N q 2)
    (fun q => prime 1 V v X Y Z L M N q 3) (fun q => prime 1 V v X Y Z L M N q 4)
    (fun q => prime 1 V v X Y Z L M N q 5) hv' ⟨hdE 0, hdE 1, hdE 2, hdE 3, hdE 4, hdE 5⟩ hk hH
  have h1 := hout.1 (uk_den_neg hv u hden)
  have h2 := hout.2
  rw [hinv, hu] at h1
  rw [hinv] at h2
  exact ⟨h1, h2⟩

/-- The uniform case of the charge theorem (p. 917: "(βρ₀/4π)(S/β) = ρ₀S/4π" is how the two sides read for a constant
density): for a constant density c in k, any set B and any time t, with no measurability at all: the charge of the
K-region is βc/4π times its volume, that volume is √(1 − (v/V)²) times the volume of B, and the two charges agree
since β√(1 − (v/V)²) = 1. -/
theorem charge_uniform {V v : ℝ} (hv : |v| < V) (B : Set (Fin 3 → ℝ)) (t c : ℝ) :
    chargeIn (fun _ => beta V v * c) (regionK V v B t)
        = beta V v * c / (4 * Real.pi) * (volume (regionK V v B t)).toReal
      ∧ chargeIn (fun _ => c) B = c / (4 * Real.pi) * (volume B).toReal
      ∧ (volume (regionK V v B t)).toReal = Real.sqrt (1 - (v / V) ^ 2) * (volume B).toReal
      ∧ chargeIn (fun _ => beta V v * c) (regionK V v B t) = chargeIn (fun _ => c) B := by
  have hvol := (eq917Charge V v hv).2.1 B t
  have hb : beta V v * Real.sqrt (1 - (v / V) ^ 2) = 1 :=
    one_div_mul_cancel (Real.sqrt_pos.mpr (one_sub_sq_pos hv)).ne'
  have h1 : chargeIn (fun _ => beta V v * c) (regionK V v B t)
      = beta V v * c / (4 * Real.pi) * (volume (regionK V v B t)).toReal := by
    unfold chargeIn
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    ring
  have h2 : chargeIn (fun _ => c) B = c / (4 * Real.pi) * (volume B).toReal := by
    unfold chargeIn
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    ring
  have h3 : (volume (regionK V v B t)).toReal = Real.sqrt (1 - (v / V) ^ 2) * (volume B).toReal := by
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2, h3]
  linear_combination (c / (4 * Real.pi) * (volume B).toReal) * hb

/-- The charged witness of `maxwellLorentz_satisfiable` seen from k: ρ′ = 1/β at every point of k (row 17 at
u_x = v with ρ = 1): a body of uniform density ρ = 1 in K moving with the velocity v has the density 1/β in the system
k in which it rests. -/
theorem satisfiable_rho' {V v : ℝ} (hv : |v| < V) (q : Pt) :
    rho6 (prime 1 V v (fun p => p 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun p => v / V * p 1)) q
      = 1 / beta V v := by
  obtain ⟨hM, -, -, hd, hρ⟩ := maxwellLorentz_satisfiable hv
  have h := (eq916Rho V v (fun _ => ![v, 0, 0]) _ _ _ _ _ _ hv hd hM q).2.2 rfl
  rw [hρ] at h
  have hb : beta V v ≠ 0 := (beta_pos hv).ne'
  rw [eq_div_iff hb]
  linear_combination -h

/-- The charge theorem (iv) on the charged witness: the charge of the K-region of a measurable B, computed from the
K-density ρ = 1 of `maxwellLorentz_satisfiable`, is the charge of B computed from the k-density 1/β, and that is
√(1 − (v/V)²)/4π times the volume of B (the K-region's volume is √(1 − (v/V)²) times B's, `Eq917Charge` (ii)). -/
theorem charge_witness {V v : ℝ} (hv : |v| < V) (B : Set (Fin 3 → ℝ)) (t : ℝ) (hB : MeasurableSet B) :
    chargeIn (fun w => rho (fun p => p 0) (fun _ => 0) (fun _ => 0) (ev (w 0) (w 1) (w 2) t)) (regionK V v B t)
        = chargeIn (fun _ => 1 / beta V v) B
      ∧ chargeIn (fun _ => 1 / beta V v) B = Real.sqrt (1 - (v / V) ^ 2) / (4 * Real.pi) * (volume B).toReal := by
  obtain ⟨hM, -, -, hd, -⟩ := maxwellLorentz_satisfiable hv
  constructor
  · exact (eq917Charge V v hv).2.2.2 (fun _ => ![v, 0, 0]) _ _ _ _ _ _ (fun _ => 1 / beta V v) B t hd hM
      (fun _ => rfl) (fun q => satisfiable_rho' hv q) hB measurable_const
  · unfold chargeIn
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    have hs : (1 : ℝ) / beta V v = Real.sqrt (1 - (v / V) ^ 2) := by
      simp only [beta, one_div, inv_inv]
    rw [hs]
    ring

/-- The convection current transforms as the coordinates (unprinted in 1905; Minkowski's four-current of 1908):
under the hypotheses of row 17, at every event q of k with p = `lorentz V (−v) q`, ρ′ = β(ρ − (v/V²)·u_x ρ),
u_ξ ρ′ = β(u_x ρ − vρ), u_η ρ′ = u_y ρ, u_ζ ρ′ = u_z ρ, the rule (t, x, y, z) ↦ (τ, ξ, η, ζ) of § 3 applied to
(ρ, u_x ρ, u_y ρ, u_z ρ). This is why the X′ row of p. 916 is exactly β times the X row (the step of
`eq916Transformed`), and why ρ′/ρ = β(1 − v u_x/V²) is also τ/t along the motion (`Eq916Velocity`). -/
theorem current_transform {V v : ℝ} (hv : |v| < V) (u : Pt → Fin 3 → ℝ) {X Y Z L M N : Pt → ℝ}
    (hd : Differentiable6 X Y Z L M N) (hM : MaxwellLorentz V u X Y Z L M N)
    (hden : ∀ p : Pt, 1 - u p 0 * v / V ^ 2 ≠ 0) (q : Pt) :
    rho6 (prime 1 V v X Y Z L M N) q
        = beta V v * (rho X Y Z (lorentz V (-v) q)
            - v / V ^ 2 * (u (lorentz V (-v) q) 0 * rho X Y Z (lorentz V (-v) q)))
      ∧ uk V v u q 0 * rho6 (prime 1 V v X Y Z L M N) q
        = beta V v * (u (lorentz V (-v) q) 0 * rho X Y Z (lorentz V (-v) q)
            - v * rho X Y Z (lorentz V (-v) q))
      ∧ uk V v u q 1 * rho6 (prime 1 V v X Y Z L M N) q
        = u (lorentz V (-v) q) 1 * rho X Y Z (lorentz V (-v) q)
      ∧ uk V v u q 2 * rho6 (prime 1 V v X Y Z L M N) q
        = u (lorentz V (-v) q) 2 * rho X Y Z (lorentz V (-v) q) := by
  set p := lorentz V (-v) q with hp
  have hr := (eq916Rho V v u X Y Z L M N hv hd hM q).2.1
  rw [mul_comm v (u p 0)] at hr
  have hd0 := hden p
  have hbne : beta V v ≠ 0 := (beta_pos hv).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr]
    ring
  · change uxi V v (u p 0) * rho6 (prime 1 V v X Y Z L M N) q = _
    rw [hr]
    unfold uxi
    calc
      (u p 0 - v) / (1 - u p 0 * v / V ^ 2) * (beta V v * (1 - u p 0 * v / V ^ 2) * rho X Y Z p)
          = ((u p 0 - v) / (1 - u p 0 * v / V ^ 2) * (1 - u p 0 * v / V ^ 2)) * (beta V v * rho X Y Z p) := by
        ring
      _ = _ := by
        rw [div_mul_cancel₀ _ hd0]
        ring
  · change ueta V v (u p 0) (u p 1) * rho6 (prime 1 V v X Y Z L M N) q = _
    rw [hr]
    unfold ueta
    rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hbne hd0)]
  · change uzeta V v (u p 0) (u p 2) * rho6 (prime 1 V v X Y Z L M N) q = _
    rw [hr]
    unfold uzeta
    rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hbne hd0)]

end Einstein1905.Elektrodynamik
