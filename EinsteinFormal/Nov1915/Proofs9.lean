import EinsteinFormal.Nov1915.Proofs8
import EinsteinFormal.Nov1915.Statements9

/-!
# Proofs of the statements for *Erklärung der Perihelbewegung des Merkur* (18 November 1915), § 2

Proves `EinsteinFormal.Nov1915.Statements9` on the layer of leg 8:
* (7) and (7a): the components of Γ with the index 4 once or three times vanish (`Γ_odd` of leg 8), and Γ is
  symmetric in its lower indices because (4b) is (`Γ_g4b_symm`), so the right side of (7) splits as `Eq7a` says.
* p. 836 and (9): dr/ds = Σ x_σ v_σ / r along a motion (`hasDerivAt_rr_comp`); v₄ e^{−α/ρ} has derivative 0, and
  |e^t − 1 − t| ≤ t² for |t| ≤ 1 (`Real.abs_exp_sub_one_sub_id_le`).
* (7b) and the Kepler remark: field identities in r, with the Σ_στ of b) summed term by term.
* (8), (10) and the energy line before (11): polar coordinates give u², Σ x v and x₁v₂ − x₂v₁ (`polar_vel` and
  after); a central acceleration λ(s) x conserves x₁v₂ − x₂v₁ (`area_const`), and an acceleration −F′(r) x/r
  conserves ½u² + F(r) (`energy_const`); each has derivative 0 on ℝ.
* The change of time variable: the chain rule for t ↦ x(t/k), with (1 − 2A)/k² = 1, and (7c) of leg 8.
* At the end: a uniform circle `circ r₀ ω` in the plane x₃ = 0 with x₄ = s (`Moves`, `Polar`, acceleration −ω² x_ν)
  meets the hypotheses of `Eq8`, `Eq10` (with the w of `eqKepler_satisfiable`), `Eq7c_time` and `EqEnergy7c`; ρ = eˢ
  with dx₄/ds = e^{α/ρ} those of `Eq9`. Each witness is fed to the theorem in an `example`.
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4

/-! ## (7), (7a), the first display of p. 836, (7b) and the Kepler remark -/

/-- (4b) is symmetric. -/
theorem g4b_symm (α : ℝ) (y : Pt) (μ ν : Fin 4) : g4b α y μ ν = g4b α y ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [g4b] <;> ring

/-- Γ^σ_μν of (4b) is symmetric in μ, ν. -/
theorem Γ_g4b_symm (α : ℝ) (x : Pt) (μ ν σ : Fin 4) : Γ (g4b α) μ ν σ x = Γ (g4b α) ν μ σ x := by
  simp only [Γ]
  rw [chr_symm isOpen_univ (fun y _ μ ν => g4b_symm α y μ ν) (Set.mem_univ x)]

/-- The third spatial index of `Fin 3` is the third of `Fin 4`. -/
theorem castSucc_two : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl

theorem eq7a : Eq7a := by
  intro α x w hx
  have z : ∀ σ ν : Fin 4, σ ≠ 3 → ν ≠ 3 → Γ (g4b α) σ 3 ν x = 0 ∧ Γ (g4b α) 3 σ ν x = 0 := by
    intro σ ν hσ hν
    constructor <;> apply Γ_odd α hx <;> simp [cnt, hσ, hν]
  have z3 : ∀ σ τ : Fin 4, σ ≠ 3 → τ ≠ 3 → Γ (g4b α) σ τ 3 x = 0 := by
    intro σ τ hσ hτ
    apply Γ_odd α hx
    simp [cnt, hσ, hτ]
  have z333 : Γ (g4b α) 3 3 3 x = 0 := Γ_odd α hx 3 3 3 (by simp [cnt]; decide)
  refine ⟨fun ν hν => ?_, ?_, z333⟩
  · simp only [rhs7, Fin.sum_univ_four, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two,
      (z 0 ν (by decide) hν).1, (z 1 ν (by decide) hν).1, (z 2 ν (by decide) hν).1,
      (z 0 ν (by decide) hν).2, (z 1 ν (by decide) hν).2, (z 2 ν (by decide) hν).2]
    ring
  · simp only [rhs7, Fin.sum_univ_four, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two, z333]
    rw [Γ_g4b_symm α x 3 0 3, Γ_g4b_symm α x 3 1 3, Γ_g4b_symm α x 3 2 3]
    simp only [z3 0 0 (by decide) (by decide), z3 0 1 (by decide) (by decide), z3 0 2 (by decide) (by decide),
      z3 1 0 (by decide) (by decide), z3 1 1 (by decide) (by decide), z3 1 2 (by decide) (by decide),
      z3 2 0 (by decide) (by decide), z3 2 1 (by decide) (by decide), z3 2 2 (by decide) (by decide)]
    ring

/-- dr/ds = Σ_σ x_σ (dx_σ/ds) / r along a motion, where r ≠ 0. -/
theorem hasDerivAt_rr_comp {x v : ℝ → Pt} {s : ℝ} (hx : rr (x s) ≠ 0)
    (hm : ∀ ν, HasDerivAt (fun s => x s ν) (v s ν) s) :
    HasDerivAt (fun s => rr (x s)) (xv (x s) (v s) / rr (x s)) s := by
  have hq : x s 0 ^ 2 + x s 1 ^ 2 + x s 2 ^ 2 ≠ 0 := by
    intro h; apply hx; simp [rr, h]
  have h := ((((hm 0).pow 2).add ((hm 1).pow 2)).add ((hm 2).pow 2)).sqrt hq
  convert h using 1
  · rfl
  · simp only [xv, rr, Pi.add_apply, Pi.pow_apply]
    norm_num
    field_simp

theorem eq836 : Eq836 := by
  intro α x v s hx hm
  refine ⟨?_, ?_⟩
  · have hr := hasDerivAt_rr_comp hx hm
    have h := ((hr.inv hx).const_mul α).const_sub 1
    have hf : (fun s => g4b α (x s) 3 3) = fun s => 1 - α * (rr (x s))⁻¹ := by
      funext s; simp [g4b, div_eq_mul_inv]
    rw [hf]
    convert h using 1
    field_simp
  · simp only [Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two, xv]
    ring

theorem eq7b : Eq7b := by
  intro α x v ν hx hν
  have xsν : xs x ν = x ν := by simp [xs, hν]
  have h1 : Γ6c α ν x * (1 + α / rr x) ^ 2
      = -(α / 2) * x ν / rr x ^ 3 * (1 + α / rr x) + α / 2 * x ν / rr x ^ 3 * (α / rr x) ^ 2 * (1 + α / rr x) := by
    simp only [Γ6c, xsν]
    field_simp
    ring
  have h2 : ∑ σ : Fin 3, ∑ τ : Fin 3, Γ6a α σ.castSucc τ.castSucc ν x * v σ.castSucc * v τ.castSucc
      = -(α * x ν / rr x ^ 3) * ∑ σ : Fin 3, ∑ τ : Fin 3,
          ((if σ = τ then 1 else 0) - 3 / 2 * (x σ.castSucc * x τ.castSucc) / rr x ^ 2) * v σ.castSucc
            * v τ.castSucc := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Γ6a, Fin.castSucc_inj]
    split_ifs <;> field_simp
  have h3 : ∑ σ : Fin 3, ∑ τ : Fin 3, Γ6a α σ.castSucc τ.castSucc ν x * v σ.castSucc * v τ.castSucc
      = -(α * x ν / rr x ^ 3) * (u2 v - 3 / 2 * (xv x v / rr x) ^ 2) := by
    have hS : ∑ σ : Fin 3, ∑ τ : Fin 3,
        ((if σ = τ then (1 : ℝ) else 0) - 3 / 2 * (x σ.castSucc * x τ.castSucc) / rr x ^ 2) * v σ.castSucc
          * v τ.castSucc = u2 v - 3 / 2 * (xv x v / rr x) ^ 2 := by
      simp [Fin.sum_univ_three, castSucc_two, u2, xv]
      field_simp
      ring
    rw [h2, hS]
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h3]
  simp only [br7b]
  ring

theorem eqKepler : EqKepler := by
  intro α r w hα h
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg α) hα
  have h1 : 0 < r - α := by linarith [le_abs_self α]
  have h2 : 0 < r + α := by linarith [neg_abs_le α]
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hc : 2 * r ^ 3 * w ^ 2 * (r - α) = α * (r + α) := by
    field_simp at h
    linear_combination h
  have e1 : 1 + α / r = (r + α) / r := by field_simp
  have e2 : 1 - (α / r) ^ 2 = (r - α) * (r + α) / r ^ 2 := by field_simp; ring
  rw [e1, e2]
  field_simp
  linear_combination hc

/-- `EqKepler` is not vacuous for an attracting mass: for 0 < α < r a circular (7b) orbit exists, with w² = α(r +
α)/(2r³(r − α)). (For α < 0 there is none, and `EqKepler` holds vacuously.) -/
theorem eqKepler_satisfiable (α r : ℝ) (hα : 0 < α) (hr : α < r) :
    ∃ w : ℝ, r * w ^ 2 = α / (2 * r ^ 2) * (1 + α / r + 2 * (r * w) ^ 2) := by
  have hr0 : 0 < r := hα.trans hr
  have h1 : 0 < r - α := by linarith
  have hq : 0 ≤ α * (r + α) / (2 * r ^ 3 * (r - α)) := by positivity
  refine ⟨Real.sqrt (α * (r + α) / (2 * r ^ 3 * (r - α))), ?_⟩
  rw [mul_pow, Real.sq_sqrt hq]
  field_simp
  ring

/-- The line element of (4b) along a velocity v, exactly: Σ g_μν v_μ v_ν = (1 − α/r) v₄² − u² − α (Σ x_σ v_σ)²/r³. With
s the proper time this is 1, which fixes the constant C of (9) as 1 + A to first order; the print's C = 1 is an unstated
affine normalization, compensated by the rescaling s√(1 − 2A) on p. 837 (a reading, not formalized). -/
theorem g4b_norm (α : ℝ) (x v : Pt) :
    ∑ μ, ∑ ν, g4b α x μ ν * v μ * v ν = (1 - α / rr x) * v 3 ^ 2 - u2 v - α * xv x v ^ 2 / rr x ^ 3 := by
  simp [Fin.sum_univ_four, g4b, u2, xv]
  ring

/-! ## Polar coordinates, the area law and the energy law: (8), (10), the energy line of (7c) -/

/-- In the plane x₃ = 0 the radius r is the polar radius. -/
theorem polar_rr {x : ℝ → Pt} {ρ φ dρ dφ : ℝ → ℝ} (hp : Polar x ρ φ dρ dφ) (s : ℝ) : rr (x s) = ρ s := by
  unfold rr
  rw [(hp s).1, (hp s).2.1, (hp s).2.2.1]
  calc
    _ = Real.sqrt (ρ s ^ 2 * (Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2)) := by
      congr 1
      ring
    _ = ρ s := by
      rw [Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (le_of_lt (hp s).2.2.2.1)]

/-- The velocity in polar coordinates. -/
theorem polar_vel {x v : ℝ → Pt} {ρ φ dρ dφ : ℝ → ℝ} (hm : Moves x v) (hp : Polar x ρ φ dρ dφ) (s : ℝ) :
    v s 0 = dρ s * Real.cos (φ s) - ρ s * Real.sin (φ s) * dφ s
    ∧ v s 1 = dρ s * Real.sin (φ s) + ρ s * Real.cos (φ s) * dφ s ∧ v s 2 = 0 := by
  have hx0 : (fun t => x t 0) = (fun t => ρ t * Real.cos (φ t)) :=
    funext (fun t => (hp t).1)
  have hx1 : (fun t => x t 1) = (fun t => ρ t * Real.sin (φ t)) :=
    funext (fun t => (hp t).2.1)
  have hx2 : (fun t => x t 2) = (fun _ : ℝ => 0) :=
    funext (fun t => (hp t).2.2.1)
  have h0 := hm s 0
  have h1 := hm s 1
  have h2 := hm s 2
  rw [hx0] at h0
  rw [hx1] at h1
  rw [hx2] at h2
  have hρ := (hp s).2.2.2.2.1
  have hφ := (hp s).2.2.2.2.2
  refine ⟨?_, ?_, h2.unique (hasDerivAt_const s 0)⟩
  · calc
      v s 0 = _ := h0.unique (hρ.mul hφ.cos)
      _ = _ := by ring
  · calc
      v s 1 = _ := h1.unique (hρ.mul hφ.sin)
      _ = _ := by ring

/-- (8a): u² = (dr² + r² dφ²)/ds². -/
theorem polar_u2 {x v : ℝ → Pt} {ρ φ dρ dφ : ℝ → ℝ} (hm : Moves x v) (hp : Polar x ρ φ dρ dφ) (s : ℝ) :
    u2 (v s) = dρ s ^ 2 + ρ s ^ 2 * dφ s ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := polar_vel hm hp s
  rw [u2, h0, h1, h2]
  linear_combination
    (dρ s ^ 2 + ρ s ^ 2 * dφ s ^ 2) * Real.cos_sq_add_sin_sq (φ s)

/-- Σ x_σ dx_σ/ds = r dr/ds. -/
theorem polar_xv {x v : ℝ → Pt} {ρ φ dρ dφ : ℝ → ℝ} (hm : Moves x v) (hp : Polar x ρ φ dρ dφ) (s : ℝ) :
    xv (x s) (v s) = ρ s * dρ s := by
  obtain ⟨h0, h1, h2⟩ := polar_vel hm hp s
  rw [xv, (hp s).1, (hp s).2.1, (hp s).2.2.1, h0, h1, h2]
  linear_combination (ρ s * dρ s) * Real.cos_sq_add_sin_sq (φ s)

/-- x₁ dx₂/ds − x₂ dx₁/ds = r² dφ/ds. -/
theorem polar_area {x v : ℝ → Pt} {ρ φ dρ dφ : ℝ → ℝ} (hm : Moves x v) (hp : Polar x ρ φ dρ dφ) (s : ℝ) :
    x s 0 * v s 1 - x s 1 * v s 0 = ρ s ^ 2 * dφ s := by
  obtain ⟨h0, h1, _⟩ := polar_vel hm hp s
  rw [(hp s).1, (hp s).2.1, h0, h1]
  linear_combination (ρ s ^ 2 * dφ s) * Real.cos_sq_add_sin_sq (φ s)

/-- The area law: under any central acceleration d²x_ν/ds² = λ(s) x_ν, x₁ dx₂/ds − x₂ dx₁/ds is constant. -/
theorem area_const {x v : ℝ → Pt} (lam : ℝ → ℝ) (hm : Moves x v)
    (ha : ∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν) (lam s * x s ν) s) :
    ∃ B : ℝ, ∀ s, x s 0 * v s 1 - x s 1 * v s 0 = B := by
  let J : ℝ → ℝ := fun s => x s 0 * v s 1 - x s 1 * v s 0
  have hJ (s : ℝ) : HasDerivAt J 0 s := by
    convert ((hm s 0).mul (ha s 1 (by decide))).sub
      ((hm s 1).mul (ha s 0 (by decide))) using 1
    ring
  refine ⟨J 0, fun s => ?_⟩
  exact is_const_of_deriv_eq_zero (fun t => (hJ t).differentiableAt)
    (fun t => (hJ t).deriv) s 0

/-- The energy law for a radial potential F: under d²x_ν/ds² = −F′(r) x_ν/r in the plane x₃ = 0, ½u² + F(r) is
constant. -/
theorem energy_const {x v : ℝ → Pt} {ρ φ dρ dφ : ℝ → ℝ} (F F' : ℝ → ℝ)
    (hF : ∀ r, 0 < r → HasDerivAt F (F' r) r) (hm : Moves x v)
    (ha : ∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν) (-(F' (rr (x s))) * x s ν / rr (x s)) s)
    (hp : Polar x ρ φ dρ dφ) :
    ∃ A : ℝ, ∀ s, 1 / 2 * (dρ s ^ 2 + ρ s ^ 2 * dφ s ^ 2) + F (ρ s) = A := by
  let E : ℝ → ℝ := fun s => 1 / 2 * u2 (v s) + F (ρ s)
  have hE (s : ℝ) : HasDerivAt E 0 s := by
    have hkin := (((ha s 0 (by decide)).pow 2).add
      ((ha s 1 (by decide)).pow 2)).add ((ha s 2 (by decide)).pow 2)
    have hpot := (hF (ρ s) (hp s).2.2.2.1).comp s (hp s).2.2.2.2.1
    have h := (hkin.const_mul (1 / 2 : ℝ)).add hpot
    change HasDerivAt E _ s at h
    apply h.congr_deriv
    rw [polar_rr hp s]
    simp only [Nat.cast_ofNat]
    calc
      _ = -F' (ρ s) / ρ s * xv (x s) (v s) + F' (ρ s) * dρ s := by
        dsimp only [xv]
        ring
      _ = 0 := by
        rw [polar_xv hm hp s]
        field_simp [ne_of_gt (hp s).2.2.2.1]
        ring
  refine ⟨E 0, fun s => ?_⟩
  rw [← polar_u2 hm hp s]
  exact is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
    (fun t => (hE t).deriv) s 0

theorem eq8 : Eq8 := by
  intro α x v ρ φ dρ dφ hm ha hp
  have hF (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun r => -(α / (2 * r))) (α / (2 * r ^ 2)) r := by
    convert (hasDerivAt_inv (ne_of_gt hr)).const_mul (-(α / 2)) using 1
    · ext t
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp only [div_eq_mul_inv]
      ring
  have hacc (s : ℝ) (ν : Fin 4) (hν : ν ≠ 3) :
      HasDerivAt (fun s => v s ν)
        (-(α / (2 * rr (x s) ^ 2)) * x s ν / rr (x s)) s := by
    convert ha s ν hν using 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  obtain ⟨A, hA⟩ := energy_const (fun r => -(α / (2 * r)))
    (fun r => α / (2 * r ^ 2)) hF hm hacc hp
  obtain ⟨B, hB⟩ := area_const (fun s => -(α / 2) / rr (x s) ^ 3) hm (by
    intro s ν hν
    convert ha s ν hν using 1
    ring)
  refine ⟨A, B, fun s => ⟨hA s, ?_⟩⟩
  rw [← polar_area hm hp s]
  exact hB s

theorem eq10 : Eq10 := by
  intro α x v ρ φ dρ dφ hm ha hp
  obtain ⟨B, hB⟩ := area_const
    (fun s => -(α / 2) / rr (x s) ^ 3 *
      br7b α (rr (x s)) (u2 (v s)) (xv (x s) (v s) / rr (x s))) hm (by
        intro s ν hν
        convert ha s ν hν using 1
        ring)
  refine ⟨B, fun s => ?_⟩
  rw [← polar_area hm hp s]
  exact hB s

theorem eqEnergy7c : EqEnergy7c := by
  intro α B x v ρ φ dρ dφ hm ha hp
  have hF (r : ℝ) (hr : 0 < r) : HasDerivAt (Phi7c α B)
      (α / (2 * r ^ 2) + 3 * α * B ^ 2 / (2 * r ^ 4)) r := by
    convert ((hasDerivAt_inv (ne_of_gt hr)).add
      (((hasDerivAt_inv (ne_of_gt hr)).pow 3).const_mul (B ^ 2))).const_mul
        (-(α / 2)) using 1
    · ext t
      change -(α / (2 * t)) * (1 + B ^ 2 / t ^ 2) =
        -(α / 2) * (t⁻¹ + B ^ 2 * t⁻¹ ^ 3)
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp only [div_eq_mul_inv, inv_pow]
      ring
  have hacc (s : ℝ) (ν : Fin 4) (hν : ν ≠ 3) :
      HasDerivAt (fun s => v s ν)
        (-(α / (2 * rr (x s) ^ 2) + 3 * α * B ^ 2 / (2 * rr (x s) ^ 4)) *
          x s ν / rr (x s)) s := by
    have hr : 0 < rr (x s) := by
      rw [polar_rr hp s]
      exact (hp s).2.2.2.1
    have hder := hF (rr (x s)) hr
    convert ha s ν hν using 1
    rw [pd_radial (Phi7c α B) (x s) (ne_of_gt hr) hder.differentiableAt ν,
      hder.deriv]
    simp only [xs, ite_eq_right hν]
    ring
  obtain ⟨A, hA⟩ := energy_const (Phi7c α B)
    (fun r => α / (2 * r ^ 2) + 3 * α * B ^ 2 / (2 * r ^ 4)) hF hm hacc hp
  refine ⟨A, fun s => ?_⟩
  linarith only [hA s]

/-! ## (9) and the change of time variable -/

theorem eq9 : Eq9 := by
  intro α ρ dρ v4 dv4 hρ hv
  let F : ℝ → ℝ := fun s => v4 s * Real.exp (-(α / ρ s))
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    have hq : HasDerivAt (fun s => α / ρ s) (-(α * dρ s / ρ s ^ 2)) s := by
      convert (hasDerivAt_const s α).div (hρ s).2.1 (ne_of_gt (hρ s).1) using 1
      ring
    convert (hρ s).2.2.mul hq.neg.exp using 1
    rw [hv s]
    ring
  constructor
  · refine ⟨F 0, fun s => ?_⟩
    have hc : F s = F 0 := is_const_of_deriv_eq_zero
      (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) s 0
    calc
      v4 s = F s * Real.exp (α / ρ s) := by
        dsimp only [F]
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = F 0 * Real.exp (α / ρ s) := by rw [hc]
  · intro s hα
    have hsmall : |α / ρ s| ≤ 1 := by
      rw [abs_div, abs_of_pos (hρ s).1]
      exact (div_le_one (hρ s).1).2 hα
    simpa only [sub_add_eq_sub_sub] using Real.abs_exp_sub_one_sub_id_le hsmall

/-- dΦ/dr for the Φ of (7c). -/
theorem hasDerivAt_Phi7c (α B : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (Phi7c α B) (α / (2 * r ^ 2) * (1 + 3 * B ^ 2 / r ^ 2)) r := by
  convert ((hasDerivAt_inv hr).add
    (((hasDerivAt_inv hr).pow 3).const_mul (B ^ 2))).const_mul (-(α / 2)) using 1
  · ext u
    simp [Phi7c, div_eq_mul_inv, inv_pow]
    ring
  · simp [div_eq_mul_inv]
    ring

theorem eq7c_time : Eq7c_time := by
  intro α A B k x v ρ φ dρ dφ hk hk₂ hx hv hp hB t
  have hkne : k ≠ 0 := ne_of_gt hk
  have ht : HasDerivAt (fun t : ℝ => t / k) (1 / k) t :=
    (hasDerivAt_id t).div_const k
  have hr : rr (x (t / k)) ≠ 0 := by
    rw [polar_rr hp]
    exact ne_of_gt (hp (t / k)).2.2.2.1
  refine ⟨fun ν hν => ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · convert (hx (t / k) ν).comp t ht using 1
      · rfl
      · ring
    · convert ((hv (t / k) ν hν).comp t ht).div_const k using 1
      · rfl
      · rw [← hk₂]
        field_simp [hkne, hr]
    · exact (eq7c α (B / k) (x (t / k)) hr ν hν).symm
  · convert ((hp (t / k)).2.2.2.2.2).comp t ht using 1
    · rfl
    · ring
  · rw [← mul_div_assoc, hB]


/-! ## The hypotheses of § 2's statements are satisfiable

A uniform circular motion in the plane x₃ = 0 with x₄ = s meets the motion hypotheses of `Eq8`, `Eq10`, `Eq7c_time` and
`EqEnergy7c` once its angular velocity fits the acceleration each prescribes; the radius of `Eq9` may vary (ρ = eˢ).
Each witness is followed by an `example` that feeds it to the theorem, so that its conjuncts are the stated hypotheses
and not a paraphrase of them. -/

/-- The circle of radius r₀ and angular velocity ω in the plane x₃ = 0, with x₄ = s. -/
noncomputable def circ (r₀ ω : ℝ) (s : ℝ) : Pt := ![r₀ * Real.cos (ω * s), r₀ * Real.sin (ω * s), 0, s]

/-- The velocity of `circ`. -/
noncomputable def circV (r₀ ω : ℝ) (s : ℝ) : Pt :=
  ![-(r₀ * ω * Real.sin (ω * s)), r₀ * ω * Real.cos (ω * s), 0, 1]

theorem circ_moves (r₀ ω : ℝ) : Moves (circ r₀ ω) (circV r₀ ω) := by
  intro s ν
  have hc : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * s) * (ω * 1)) s :=
    ((hasDerivAt_id s).const_mul ω).cos
  have hs : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * s) * (ω * 1)) s :=
    ((hasDerivAt_id s).const_mul ω).sin
  fin_cases ν
  · show HasDerivAt (fun s => r₀ * Real.cos (ω * s)) (-(r₀ * ω * Real.sin (ω * s))) s
    convert hc.const_mul r₀ using 1
    ring
  · show HasDerivAt (fun s => r₀ * Real.sin (ω * s)) (r₀ * ω * Real.cos (ω * s)) s
    convert hs.const_mul r₀ using 1
    ring
  · show HasDerivAt (fun _ => (0 : ℝ)) 0 s
    exact hasDerivAt_const s 0
  · show HasDerivAt (fun s => s) 1 s
    exact hasDerivAt_id s

theorem circ_polar {r₀ : ℝ} (hr : 0 < r₀) (ω : ℝ) :
    Polar (circ r₀ ω) (fun _ => r₀) (fun s => ω * s) (fun _ => 0) (fun _ => ω) := by
  intro s
  refine ⟨by simp [circ], by simp [circ], by simp [circ], hr, hasDerivAt_const s r₀, ?_⟩
  simpa using (hasDerivAt_id s).const_mul ω

theorem circ_acc (r₀ ω : ℝ) (s : ℝ) (ν : Fin 4) (hν : ν ≠ 3) :
    HasDerivAt (fun s => circV r₀ ω s ν) (-ω ^ 2 * circ r₀ ω s ν) s := by
  have hc : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * s) * (ω * 1)) s :=
    ((hasDerivAt_id s).const_mul ω).cos
  have hs : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * s) * (ω * 1)) s :=
    ((hasDerivAt_id s).const_mul ω).sin
  fin_cases ν
  · show HasDerivAt (fun s => -(r₀ * ω * Real.sin (ω * s))) (-ω ^ 2 * (r₀ * Real.cos (ω * s))) s
    convert (hs.const_mul (r₀ * ω)).neg using 1
    ring
  · show HasDerivAt (fun s => r₀ * ω * Real.cos (ω * s)) (-ω ^ 2 * (r₀ * Real.sin (ω * s))) s
    convert hc.const_mul (r₀ * ω) using 1
    ring
  · show HasDerivAt (fun _ => (0 : ℝ)) (-ω ^ 2 * 0) s
    rw [mul_zero]
    exact hasDerivAt_const s 0
  · exact absurd rfl hν

theorem circ_rr {r₀ : ℝ} (hr : 0 < r₀) (ω s : ℝ) : rr (circ r₀ ω s) = r₀ :=
  polar_rr (circ_polar hr ω) s

/-- The hypotheses of `Eq8` are satisfiable: the circle of radius 1 and angular velocity 1 under α = 2 (the Newtonian ω²
= α/(2r₀³)). -/
theorem eq8_satisfiable : ∃ (α : ℝ) (x v : ℝ → Pt) (ρ φ dρ dφ : ℝ → ℝ), Moves x v ∧
    (∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν) (-(α / 2) * x s ν / rr (x s) ^ 3) s) ∧
    Polar x ρ φ dρ dφ := by
  refine ⟨2, circ 1 1, circV 1 1, fun _ => 1, fun s => 1 * s, fun _ => 0, fun _ => 1, circ_moves 1 1, ?_,
    circ_polar one_pos 1⟩
  intro s ν hν
  convert circ_acc 1 1 s ν hν using 1
  rw [circ_rr one_pos]
  ring

example : True := by
  obtain ⟨α, x, v, ρ, φ, dρ, dφ, hm, ha, hp⟩ := eq8_satisfiable
  have _ := eq8 α x v ρ φ dρ dφ hm ha hp
  trivial

/-- The hypotheses of `Eq10` are satisfiable for every 0 < α < r: the circle of radius r traversed with the w of
`eqKepler_satisfiable`, whose equation is (7b) on the circle (dr/ds = 0, u = r w). -/
theorem eq10_satisfiable (α r : ℝ) (hα : 0 < α) (hr : α < r) :
    ∃ (x v : ℝ → Pt) (ρ φ dρ dφ : ℝ → ℝ), Moves x v ∧
      (∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν)
        (-(α / 2) * x s ν / rr (x s) ^ 3 * br7b α (rr (x s)) (u2 (v s)) (xv (x s) (v s) / rr (x s))) s) ∧
      Polar x ρ φ dρ dφ := by
  obtain ⟨w, hw⟩ := eqKepler_satisfiable α r hα hr
  have hr0 : 0 < r := hα.trans hr
  refine ⟨circ r w, circV r w, fun _ => r, fun s => w * s, fun _ => 0, fun _ => w, circ_moves r w, ?_,
    circ_polar hr0 w⟩
  intro s ν hν
  convert circ_acc r w s ν hν using 1
  rw [circ_rr hr0, polar_u2 (circ_moves r w) (circ_polar hr0 w) s, polar_xv (circ_moves r w) (circ_polar hr0 w) s]
  simp only [br7b]
  have hw' : w ^ 2 = α / (2 * r ^ 3) * (1 + α / r + 2 * (r * w) ^ 2) := by
    have hr0' : r ≠ 0 := hr0.ne'
    field_simp at hw ⊢
    linear_combination hw
  conv_rhs => rw [hw']
  field_simp
  ring

example (α r : ℝ) (hα : 0 < α) (hr : α < r) : True := by
  obtain ⟨x, v, ρ, φ, dρ, dφ, hm, ha, hp⟩ := eq10_satisfiable α r hα hr
  have _ := eq10 α x v ρ φ dρ dφ hm ha hp
  trivial

/-- The hypotheses of `Eq7c_time` are satisfiable: the circle of radius 1 and angular velocity 1 under α = ½ with A = 0
(k = 1) and B = 1: the bracket 1 − 2A + 3B²/r² is 4, and (α/2)·4 = 1 = ω². -/
theorem eq7c_time_satisfiable : ∃ (α A B k : ℝ) (x v : ℝ → Pt) (ρ φ dρ dφ : ℝ → ℝ), 0 < k ∧ k ^ 2 = 1 - 2 * A ∧
    Moves x v ∧
    (∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν)
      (-(α / 2) * x s ν / rr (x s) ^ 3 * (1 - 2 * A + 3 * B ^ 2 / rr (x s) ^ 2)) s) ∧
    Polar x ρ φ dρ dφ ∧ ∀ s, ρ s ^ 2 * dφ s = B := by
  refine ⟨1 / 2, 0, 1, 1, circ 1 1, circV 1 1, fun _ => 1, fun s => 1 * s, fun _ => 0, fun _ => 1, one_pos,
    by norm_num, circ_moves 1 1, ?_, circ_polar one_pos 1, fun s => by norm_num⟩
  intro s ν hν
  convert circ_acc 1 1 s ν hν using 1
  rw [circ_rr one_pos]
  ring

example : True := by
  obtain ⟨α, A, B, k, x, v, ρ, φ, dρ, dφ, hk, hk₂, hm, ha, hp, hB⟩ := eq7c_time_satisfiable
  have _ := eq7c_time α A B k x v ρ φ dρ dφ hk hk₂ hm ha hp hB
  trivial

/-- The hypotheses of `EqEnergy7c` are satisfiable: the circle of radius 1 and angular velocity 1 under α = ½ and B = 1,
where −∂Φ/∂x_ν = −(α/2)(x_ν/r³)(1 + 3B²/r²) = −x_ν (`Eq7c`). -/
theorem eqEnergy7c_satisfiable : ∃ (α B : ℝ) (x v : ℝ → Pt) (ρ φ dρ dφ : ℝ → ℝ), Moves x v ∧
    (∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν) (-pd (fun y => Phi7c α B (rr y)) ν (x s)) s) ∧
    Polar x ρ φ dρ dφ := by
  refine ⟨1 / 2, 1, circ 1 1, circV 1 1, fun _ => 1, fun s => 1 * s, fun _ => 0, fun _ => 1, circ_moves 1 1, ?_,
    circ_polar one_pos 1⟩
  intro s ν hν
  have hx : rr (circ 1 1 s) ≠ 0 := by rw [circ_rr one_pos]; exact one_ne_zero
  rw [eq7c (1 / 2) 1 (circ 1 1 s) hx ν hν]
  convert circ_acc 1 1 s ν hν using 1
  rw [circ_rr one_pos]
  ring

example : True := by
  obtain ⟨α, B, x, v, ρ, φ, dρ, dφ, hm, ha, hp⟩ := eqEnergy7c_satisfiable
  have _ := eqEnergy7c α B x v ρ φ dρ dφ hm ha hp
  trivial

/-- The hypotheses of `Eq9` are satisfiable for every α, with a radius that varies: ρ = eˢ and dx₄/ds = exp(α e^{−s}) =
e^{α/ρ}, the solution with C = 1. -/
theorem eq9_satisfiable (α : ℝ) : ∃ ρ dρ v4 dv4 : ℝ → ℝ,
    (∀ s, 0 < ρ s ∧ HasDerivAt ρ (dρ s) s ∧ HasDerivAt v4 (dv4 s) s) ∧
    ∀ s, dv4 s = -(α * dρ s / ρ s ^ 2) * v4 s := by
  refine ⟨Real.exp, Real.exp, fun s => Real.exp (α * Real.exp (-s)),
    fun s => -(α * Real.exp s / Real.exp s ^ 2) * Real.exp (α * Real.exp (-s)),
    fun s => ⟨Real.exp_pos s, Real.hasDerivAt_exp s, ?_⟩, fun s => rfl⟩
  have h : HasDerivAt (fun x => Real.exp (α * Real.exp (-x)))
      (Real.exp (α * Real.exp (-s)) * (α * (Real.exp (-s) * -1))) s :=
    (((hasDerivAt_id s).neg.exp).const_mul α).exp
  convert h using 1
  show -(α * Real.exp s / Real.exp s ^ 2) * Real.exp (α * Real.exp (-s)) = _
  rw [Real.exp_neg]
  have := (Real.exp_pos s).ne'
  field_simp

example (α : ℝ) : True := by
  obtain ⟨ρ, dρ, v4, dv4, h1, h2⟩ := eq9_satisfiable α
  have _ := eq9 α ρ dρ v4 dv4 h1 h2
  trivial

end Einstein1915.Nov18
