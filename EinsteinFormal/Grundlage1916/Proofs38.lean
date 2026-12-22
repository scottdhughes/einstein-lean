import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs37
import EinsteinFormal.Grundlage1916.Statements38
import EinsteinFormal.Nov1915.Proofs11
import EinsteinFormal.Nov1915.Proofs10
import EinsteinFormal.Nov1915.Proofs9

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 22, leg 38

The eleven Props of `Statements38.lean`.

* Roots and first-order parts: c d² = 1 with c, d > 0 exactly when d = 1/√c (`pos_root`); 1/√f has the first-order
  part −f′/2 where f(0) = 1 (`hasDerivAt_inv_sqrt`); ds² of d times a coordinate vector is g_ii d²
  (`quad_smul_single`, `e1_eq`, `e2_eq`, `e4_eq`).
* p. 818, g = −1: (4) + ε h = (4)(1 + ε (4) h) (`gfam_factor`, (4)² = 1), so det = −det(1 + ε (4) h), whose first-order
  part is −tr((4) h) by Mathlib's `Matrix.det_one_add_smul` with a polynomial remainder; `eqDet818`, its (ii) by the
  uniqueness of the derivative.
* (70): leg 8's `g4b` row by row, the symmetry of leg 8's `cond4b`, and the field equations to first order through
  leg 31's `row47_eq_L16a` (leg 30's `row47` is leg 3's `L16a` for a symmetric field) and leg 8's `eq1_first`,
  `eq3_first`.
* (70a): outside the sphere `ballPot` is −C M/r (`ballPot_out`), and an equation α/r = k/r at every point outside
  holds exactly when α = k (tested at r = 2R); `eqAlpha70a`.
* The rods and the clock: g₁₁ = −(1 + α/r), g₂₂ = −1 on the x-axis (`g4b_pl00`, `g4b_pl11`), g₄₄ = 1 − α/r (`g4b_33`);
  `eq71`, `eq71a`, `eq72`, its (iii) through the sign of the closed form inside and outside the sphere.
* Light: √(−g₄₄/g₂₂) is leg 11's `c5 α x e2` (`sqrt_ratio_eq_c5`), so (73) and its first-order part are leg 11's
  `eq5` and `eq5First`; `gamPrinted` = 2 − `c5first` (`gamPrinted_eq`), so its ∂/∂x₁ is the negative and B is
  −2α/Δ by leg 11's `eqDeflection`; `eqGamma822`, `eq74`.
* (75): leg 10's `eq14` read backwards; Newton's a³(2π/T)² = KM with ϰ = 8πK/c² makes a³(2π/(cT))² = α/2 exactly
  when α = ϰM/4π; `eq75`.
* The plane of the orbit: the space brackets of (70) are α x_a S_στ (`jbr_space`, `Sc70`), (70) maps the space
  vector x to −(1 + α/r) x (`g4b_mulVec_xs`), so the inverse maps it to a multiple of itself, 0 where (70) is
  singular (`inv_mulVec_xs`), and every Γ^ν_στ with ν spatial is a multiple of x_ν (`Γ_central`, leg 8's `Γ_g4b`,
  `inv_block`); `eqCentral70`. Then x_i v_j − x_j v_i has the derivative 0 (`const_of_deriv_zero`), the two
  components with a 3 vanish at s = 0, and x · (x × v) = 0 forces x₃ = 0 where x₁v₂ − x₂v₁ ≠ 0; `eqPlanar70`, with
  the control x = (1, s, s², 0).
* Further lemmas: ds² of (70) in closed form (`quad_g4b`); the rod in every space direction n, of coordinate length
  1/√(1 + α(x·n)²/r³), first-order part −(x·n)²/(2r³), shorter than 1 for α > 0 exactly when x·n ≠ 0
  (`rod_every_direction`); (73) in every direction, leg 11's `Eq5` (`light_every_direction`); the root of `EqGamma822`
  (iii) is 0 at α = r (`light_root_zero`), and fails (73) without 1 − α/r ≥ 0 (`light_needs_sign`); the integrability
  `Eq74` (ii) leaves implicit (`huygens_c5first_integrable`); `Eq70` (iii)'s first-order clause fails for h₄₄ = r²
  (`row47_first_not_automatic`, through leg 37's `eqDelta818`); the plane without the non-radial hypothesis (`angmom70`,
  `eqPlanar70_all`, with dr/ds = x·v/r where r ≠ 0, `hasDerivAt_rr`, and r = |s| along (s, 0, 0, 0),
  `rr_line_not_differentiable`); the control obeys (7) for no α and keeps r ≥ 1 (`planar70_control_strict`).
* Polar coordinates: a C¹ motion in x₃ = 0 with r ≠ 0 has leg 9's `Polar`, ρ = r, φ = θ₀ + ∫₀ˢ (x₁v₂ − x₂v₁)/r²
  (`polar_of_plane`), so a motion under (7) for (70) that starts in the plane with its velocity in it has them
  (`polar_of_motion70`): legs 9–10 need no planarity hypothesis.
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (rr rr_sq g4b eta4 c5 c5first e2 pl huygens rayVel rhs7 Moves u2 xv xs eq5 eq5First
  eqDeflection eq14 cond4b eq1_first eq3_first g4b_symm Polar continuous_rr)
open Matrix Finset Filter Topology

namespace Einstein1916.Grundlage

/-! ## Roots and first-order parts -/

/-- For c > 0 and d > 0, c d² = 1 exactly when d = 1/√c. -/
theorem pos_root {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : c * d ^ 2 = 1 ↔ d = 1 / Real.sqrt c := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  rw [eq_div_iff hs.ne']
  have hsq : (d * Real.sqrt c) ^ 2 = c * d ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le]; ring
  have hp : 0 < d * Real.sqrt c := mul_pos hd hs
  constructor
  · intro h
    have h1 : (d * Real.sqrt c) ^ 2 = 1 := by rw [hsq, h]
    nlinarith
  · intro h; rw [← hsq, h]; norm_num

/-- 1/√f has the first-order part −f′/2 at 0 where f(0) = 1. -/
theorem hasDerivAt_inv_sqrt {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 1) :
    HasDerivAt (fun a => 1 / Real.sqrt (f a)) (-f' / 2) 0 := by
  have hs := hf.sqrt (by rw [h0]; norm_num)
  have hi := hs.inv (by rw [h0]; norm_num)
  simp only [one_div]
  refine hi.congr_deriv ?_
  rw [h0]; norm_num; ring

theorem rr_pl_axis {r : ℝ} (hr : 0 < r) : rr (pl r 0) = r := by
  simp [rr, pl, Real.sqrt_sq hr.le]

theorem g4b_pl00 (α : ℝ) {r : ℝ} (hr : 0 < r) : g4b α (pl r 0) 0 0 = -(1 + α / r) := by
  have h := rr_pl_axis hr
  simp only [g4b, Matrix.of_apply, h]
  simp [pl]
  field_simp
  ring

theorem g4b_pl11 (α : ℝ) (r : ℝ) : g4b α (pl r 0) 1 1 = -1 := by
  simp [g4b, pl]

theorem quad_smul_single (G : Matrix (Fin 4) (Fin 4) ℝ) (d : ℝ) (i : Fin 4) :
    quad G (d • (Pi.single i 1 : Pt)) = G i i * d ^ 2 := by
  simp only [quad, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem e1_eq : e1 = (Pi.single 0 1 : Pt) := by
  ext i; fin_cases i <;> simp [e1]

theorem e2_eq : e2 = (Pi.single 1 1 : Pt) := by
  ext i; fin_cases i <;> simp [e2]

theorem e4_eq : e4 = (Pi.single 3 1 : Pt) := by
  ext i; fin_cases i <;> simp [e4]

/-! ## § 22's first paragraph: the determinant along the family -/

theorem flat_mul_flat (y : Pt) : flatMetric y * flatMetric y = 1 := by
  simp only [flatMetric, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  arith_congr
  funext i; fin_cases i <;> simp

theorem gfam_factor (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (y : Pt) :
    gfam h ε y = flatMetric y * (1 + ε • (flatMetric y * h y)) := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, flat_mul_flat, Matrix.one_mul]
  simp [gfam]

theorem det_flat_eq (y : Pt) : (flatMetric y).det = -1 := by
  simp [flatMetric, Matrix.det_diagonal, Fin.prod_univ_four]

theorem trace_flat_mul (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) :
    (flatMetric y * h y).trace = -h y 0 0 - h y 1 1 - h y 2 2 + h y 3 3 := by
  simp [Matrix.trace, Fin.sum_univ_four, flatMetric, Matrix.diagonal_mul]
  ring

theorem eqDet818 : EqDet818 := by
  have hd : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
      HasDerivAt (fun ε => (gfam h ε y).det) (h y 0 0 + h y 1 1 + h y 2 2 - h y 3 3) 0 := by
    intro h y
    set M := flatMetric y * h y
    set P := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
    have he : ∀ ε, (gfam h ε y).det = -1 + ε * (-(M.trace) - P.eval ε * ε) := by
      intro ε
      rw [gfam_factor, Matrix.det_mul, det_flat_eq, Matrix.det_one_add_smul]
      ring
    have hc : ContinuousAt (fun ε => -(M.trace) - P.eval ε * ε) 0 :=
      (continuousAt_const.sub ((Polynomial.continuous P).continuousAt.mul continuousAt_id))
    have h1 := (hasDerivAt_mul_self hc).const_add (-1)
    rw [show (fun ε => (gfam h ε y).det) = fun ε => -1 + ε * (-(M.trace) - P.eval ε * ε) from funext he]
    refine h1.congr_deriv ?_
    simp only [M, trace_flat_mul]; ring
  refine ⟨fun h y => ⟨by rw [gfam_zero]; exact det_flat_eq y, hd h y⟩, fun h y h33 h0 hz => ?_, ?_⟩
  · have := (hd h y).unique hz
    rw [h0 0 0 (by decide), h0 1 1 (by decide), h0 2 2 (by decide)] at this
    exact h33 (by linarith)
  · intro α x hx
    have hsq := rr_sq x
    simp only [g4b, Matrix.of_apply]
    simp
    field_simp
    rw [hsq]; ring

/-! ## (70) -/

theorem g4b_33 (α : ℝ) (x : Pt) : g4b α x 3 3 = 1 - α / rr x := by simp [g4b]

theorem eq70 : Eq70 := by
  refine ⟨fun α x => ⟨fun ρ σ hρ hσ => ?_, fun ρ hρ => ?_, g4b_33 α x, rfl, Real.sqrt_nonneg _⟩,
    fun α O hO h3 h33 y => (cond4b α).2.1 O hO h3 h33 y, fun y hy μ ν => ?_⟩
  · simp only [g4b, Matrix.of_apply, hρ, hσ, and_false, or_self, ite_false]; ring
  · simp [g4b, hρ]
  · have hrow : ∀ α : ℝ, row47 (g4b α) y μ ν = Einstein1915.Nov4.L16a (g4b α) μ ν y := fun α =>
      row47_eq_L16a isOpen_univ (fun z _ μ ν => g4b_symm α z μ ν) (Set.mem_univ y) μ ν
    obtain ⟨h0, hd, -, -⟩ := eq1_first y hy μ ν
    obtain ⟨e0, ed, -⟩ := eq3_first y hy
    refine ⟨by rw [hrow]; exact h0, ?_, e0, ed⟩
    rw [show (fun α => row47 (g4b α) y μ ν) = fun α => Einstein1915.Nov4.L16a (g4b α) μ ν y from funext hrow]
    exact hd

/-! ## (70a) against (67), (68a) and (72) -/

theorem ballPot_out {C ρ₀ R : ℝ} {x : Pt} (hx : R < rr x) :
    ballPot C ρ₀ R x = -C * (ballMass ρ₀ R / rr x) := by
  simp [ballPot, ballMass, not_le.2 hx]

theorem eqAlpha70a : EqAlpha70a := by
  intro κ ρ₀ R α hR
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have key : ∀ k : ℝ, (∀ x : Pt, R < rr x → α / rr x = k / rr x) ↔ α = k := by
    intro k; constructor
    · intro h
      have hx : R < rr (pl (2 * R) 0) := by rw [rr_pl_axis (by linarith)]; linarith
      exact (div_left_inj' (lt_trans hR hx).ne').1 (h _ hx)
    · intro h x _; rw [h]
  refine ⟨?_, ?_, ?_⟩
  · rw [← key]
    refine forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [g4b_33, ballPot_out hx]
    have e : 2 * (κ / (8 * Real.pi)) * (ballMass ρ₀ R / rr x) = κ * ballMass ρ₀ R / (4 * Real.pi) / rr x := by
      field_simp; ring
    constructor <;> intro h <;> linarith
  · rw [← key]
    refine forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [ballPot_out hx]
    have hpos : 0 < rr x := lt_trans hR hx
    have e : κ / (8 * Real.pi) * (-(-1) * (ballMass ρ₀ R / rr x)) * 2
        = κ * ballMass ρ₀ R / (4 * Real.pi) / rr x := by
      field_simp; ring
    have e2 : α / (2 * rr x) * 2 = α / rr x := by field_simp
    constructor <;> intro h <;> nlinarith
  · rw [← key]
    refine forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [g4b_33, ballPot_out hx]
    have e : κ / (8 * Real.pi) * (ballMass ρ₀ R / rr x) = κ * ballMass ρ₀ R / (8 * Real.pi) / rr x := by
      field_simp
    constructor <;> intro h <;> linarith

/-! ## The rods: (71) and (71a) -/

theorem eq71 : Eq71 := by
  refine ⟨fun G d => by rw [e1_eq, quad_smul_single], fun G d hG hd => ?_, fun α r hr => g4b_pl00 α hr,
    fun r hr => ?_⟩
  · rw [e1_eq, quad_smul_single, ← pos_root (by linarith) hd]
    constructor <;> intro h <;> linarith
  · refine ⟨by rw [g4b_pl00 0 hr]; simp, ?_⟩
    have hd : HasDerivAt (fun α : ℝ => 1 + α / r) (1 / r) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const r).const_add 1
    have := hasDerivAt_inv_sqrt (f := fun α : ℝ => 1 + α / r) hd (by simp)
    convert this using 1
    · funext α; rw [g4b_pl00 α hr, neg_neg]
    · ring

theorem eq71a : Eq71a := by
  intro r hr
  refine ⟨fun α d => ⟨g4b_pl11 α r, by rw [e2_eq, quad_smul_single, g4b_pl11]; ring⟩, fun α d hd => ?_,
    (eq71.2.2.2 r hr).2, ?_, div_ne_zero (by norm_num) (by linarith)⟩
  · rw [e2_eq, quad_smul_single, g4b_pl11]
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; norm_num
  · rw [show (fun α => 1 / Real.sqrt (-g4b α (pl r 0) 1 1)) = fun _ => (1 : ℝ) from
      funext fun α => by rw [g4b_pl11]; simp]
    exact hasDerivAt_const 0 1

/-! ## The clock: (72) -/

theorem eq72 : Eq72 := by
  refine ⟨fun G d => ⟨by rw [e4_eq, quad_smul_single], fun hG hd => ?_⟩, fun h y => ?_, fun κ ρ₀ R y => ?_,
    fun y hy => ?_⟩
  · rw [e4_eq, quad_smul_single]; exact pos_root hG hd
  · have h33 : ∀ ε, gfam h ε y 3 3 = 1 + ε * h y 3 3 := fun ε => by rw [gfam_apply, flat_apply]; simp
    refine ⟨by rw [h33]; simp, ?_⟩
    have hd : HasDerivAt (fun ε : ℝ => 1 + ε * h y 3 3) (h y 3 3) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h y 3 3)).const_add 1
    have := hasDerivAt_inv_sqrt (f := fun ε : ℝ => 1 + ε * h y 3 3) hd (by simp)
    convert this using 1
    funext ε; rw [h33]
  · refine ⟨by unfold ballPot; split_ifs <;> ring, fun hκ hρ hR => ?_⟩
    have hpos : 0 < ballPot (-1) ρ₀ R y := by
      unfold ballPot
      split_ifs with hin
      · have h0 : 0 ≤ rr y := Real.sqrt_nonneg _
        have hq : 0 < R ^ 2 - rr y ^ 2 / 3 := by nlinarith
        have e : -(-1 : ℝ) * (2 * Real.pi * ρ₀ * (R ^ 2 - rr y ^ 2 / 3))
            = 2 * Real.pi * ρ₀ * (R ^ 2 - rr y ^ 2 / 3) := by ring
        rw [e]; exact mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hρ) hq
      · have hy : 0 < rr y := by linarith [not_le.1 hin]
        have e : -(-1 : ℝ) * (4 * Real.pi / 3 * ρ₀ * R ^ 3 / rr y) = 4 * Real.pi / 3 * ρ₀ * R ^ 3 / rr y := by
          ring
        rw [e]; exact div_pos (by positivity) hy
    exact mul_pos (by positivity) hpos
  · refine ⟨by rw [g4b_33]; simp, ?_⟩
    have hd : HasDerivAt (fun α : ℝ => 1 + α * -(1 / rr y)) (-(1 / rr y)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-(1 / rr y))).const_add 1
    have := hasDerivAt_inv_sqrt (f := fun α : ℝ => 1 + α * -(1 / rr y)) hd (by simp)
    convert this using 1
    · funext α; rw [g4b_33]; ring_nf
    · ring

/-! ## Light: (73), γ, B, (74) -/

theorem xv_e2 (x : Pt) : xv x e2 = x 1 := by simp [xv, e2]

theorem g4b_11 (α : ℝ) (x : Pt) : g4b α x 1 1 = -(1 + α * xv x e2 ^ 2 / rr x ^ 3) := by
  rw [xv_e2]; simp [g4b]; ring

theorem sqrt_ratio_eq_c5 (α : ℝ) (x : Pt) : Real.sqrt (-g4b α x 3 3 / g4b α x 1 1) = c5 α x e2 := by
  rw [g4b_11, g4b_33, neg_div_neg_eq]; rfl

theorem gamPrinted_eq (α : ℝ) (x : Pt) : gamPrinted α x = 2 - c5first α x e2 := by
  simp only [gamPrinted, c5first, xv_e2, div_pow]; ring

theorem eqGamma822 : EqGamma822 := by
  refine ⟨fun y dx => quad_flat y dx, fun n γ hn hγ => ?_, fun α γ x hα h1 hγ => ?_, fun x => ?_,
    fun x hx => ?_⟩
  · have e : (γ * n 0 / 1) ^ 2 + (γ * n 1 / 1) ^ 2 + (γ * n 2 / 1) ^ 2 = γ ^ 2 := by
      have : (γ * n 0 / 1) ^ 2 + (γ * n 1 / 1) ^ 2 + (γ * n 2 / 1) ^ 2 = γ ^ 2 * u2 n := by simp only [u2]; ring
      rw [this, hn, mul_one]
    simp only [vSpeed, rayVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [e, Real.sqrt_sq hγ]
  · rw [sqrt_ratio_eq_c5]
    refine ⟨?_, rfl⟩
    have hu : u2 e2 = 1 := by simp [u2, e2]
    exact (Einstein1915.Nov18.eq5 α x e2 γ hu hα h1 hγ).1
  · refine ⟨by rw [sqrt_ratio_eq_c5]; exact (eq5First x e2).1, ?_, fun α => ?_⟩
    · rw [show (fun α => Real.sqrt (-g4b α x 3 3 / g4b α x 1 1)) = fun α => c5 α x e2 from
        funext fun α => sqrt_ratio_eq_c5 α x]
      refine (eq5First x e2).2.1.congr_deriv ?_
      rw [xv_e2, div_pow]
    · simp only [c5first, xv_e2, div_pow]
  · have hr : 0 < rr x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)
    have hc : 0 < (1 + x 1 ^ 2 / rr x ^ 2) / (2 * rr x) := by positivity
    refine ⟨?_, fun h => by rw [neg_div] at h; linarith⟩
    have hd := ((hasDerivAt_id (0 : ℝ)).mul_const ((1 + x 1 ^ 2 / rr x ^ 2) / (2 * rr x))).const_add 1
    convert hd using 1
    · funext α; simp only [gamPrinted, id]; ring
    · ring

theorem eq74 : Eq74 := by
  refine ⟨fun γ y => ?_, fun α Δ hΔ => (eqDeflection α Δ hΔ).2.2, fun α Δ hΔ => ?_, fun κ M α Δ hΔ => ?_,
    fun κ K M c Δ hc hκ => ?_⟩
  · simp only [pd, map_neg, neg_neg]
  · have hp : ∀ y, pd (gamPrinted α) 0 y = -pd (fun x => c5first α x e2) 0 y := fun y => by
      rw [show gamPrinted α = fun x => 2 - c5first α x e2 from funext (gamPrinted_eq α)]
      simp [pd, fderiv_const_sub]
    obtain ⟨-, hi, hb⟩ := eqDeflection α Δ hΔ
    refine ⟨by simp only [hp]; exact hi.neg, ?_⟩
    simp only [huygens, hp, MeasureTheory.integral_neg]
    rw [← hb]; rfl
  · have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    refine ⟨?_, by field_simp; ring⟩
    have e : 2 * α / Δ - κ * M / (4 * Real.pi * Δ) = (α - κ * M / (8 * Real.pi)) * (2 / Δ) := by
      field_simp; ring
    have h2 : (2 / Δ) ≠ 0 := div_ne_zero two_ne_zero hΔ
    rw [← sub_eq_zero, e, mul_eq_zero, sub_eq_zero]
    exact or_iff_left h2
  · have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    subst hκ
    refine ⟨?_, ?_⟩ <;> field_simp
    ring

theorem eq75 : Eq75 := by
  refine ⟨fun α a e T c h => (eq14 α a e T c h).symm, fun κ K M a T c α hc hT hκ hK => ?_⟩
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : a ^ 3 * (2 * Real.pi / (c * T)) ^ 2 = K * M / c ^ 2 := by
    rw [← hK]; field_simp
  have e2 : κ * M / (4 * Real.pi) = 2 * (K * M / c ^ 2) := by
    rw [hκ]; field_simp; ring
  rw [e, e2]
  constructor <;> intro h <;> linarith

/-! ## The plane of the orbit -/

open Einstein1915.Nov18 (Dh ee tt Γ_g4b inv_block) in
/-- The scalar of the space brackets of (70): [στ, a] = α x_a S_στ for a = 1, 2, 3. -/
noncomputable def Sc70 (x : Pt) (σ τ : Fin 4) : ℝ :=
  -ee σ τ / rr x ^ 3 + 3 / 2 * (xs x σ * xs x τ) / rr x ^ 5 - 1 / 2 * tt σ τ / rr x ^ 3

open Einstein1915.Nov18 (Dh ee tt) in
theorem jbr_space (x : Pt) (σ τ a : Fin 4) (ha : a ≠ 3) :
    Einstein1915.Nov4.jbr (Dh x) σ τ a = xs x a * Sc70 x σ τ := by
  fin_cases σ <;> fin_cases τ <;> fin_cases a <;> simp_all [Einstein1915.Nov4.jbr, Dh, Sc70, ee, tt, xs] <;> ring

theorem g4b_mulVec_xs (α : ℝ) {x : Pt} (hx : rr x ≠ 0) :
    (g4b α x).mulVec (xs x) = (-(1 + α / rr x)) • xs x := by
  have hsq := rr_sq x
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, g4b, xs] <;> field_simp
  · linear_combination (x 0 * α) * hsq
  · linear_combination (x 1 * α) * hsq
  · linear_combination (x 2 * α) * hsq

theorem xs_ne_zero {x : Pt} (hx : rr x ≠ 0) : xs x ≠ 0 := by
  intro h
  have h0 : x 0 = 0 := by simpa [xs] using congrFun h 0
  have h1 : x 1 = 0 := by simpa [xs] using congrFun h 1
  have h2 : x 2 = 0 := by simpa [xs] using congrFun h 2
  exact hx (by simp [rr, h0, h1, h2])

theorem inv_mulVec_xs (α : ℝ) {x : Pt} (hx : rr x ≠ 0) : ∃ m : ℝ, (g4b α x)⁻¹.mulVec (xs x) = m • xs x := by
  by_cases hd : IsUnit (g4b α x).det
  · set c := -(1 + α / rr x)
    have e : xs x = c • (g4b α x)⁻¹.mulVec (xs x) := by
      rw [← Matrix.mulVec_smul, ← g4b_mulVec_xs α hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd,
        Matrix.one_mulVec]
    have hc : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at e; exact xs_ne_zero hx e
    refine ⟨c⁻¹, ?_⟩
    rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul, ← e]
  · refine ⟨0, ?_⟩
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hd, Matrix.zero_mulVec, zero_smul]

theorem Γ_central (α : ℝ) {x : Pt} (hx : rr x ≠ 0) (m : ℝ) (hm : (g4b α x)⁻¹.mulVec (xs x) = m • xs x)
    (σ τ ν : Fin 4) (hν : ν ≠ 3) :
    Einstein1915.Nov4.Γ (g4b α) σ τ ν x = -(α * m * Sc70 x σ τ) * x ν := by
  rw [Einstein1915.Nov18.Γ_g4b α hx]
  have hs : ∑ a, (g4b α x)⁻¹ ν a * Einstein1915.Nov4.jbr (Einstein1915.Nov18.Dh x) σ τ a
      = Sc70 x σ τ * (g4b α x)⁻¹.mulVec (xs x) ν := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = 3
    · subst ha; rw [(Einstein1915.Nov18.inv_block α hx ν hν).1]; ring
    · rw [jbr_space x σ τ a ha]; ring
  simp only [Einstein1915.Nov4.jΓ]
  rw [hs, hm]
  simp [xs, hν]; ring

theorem eqCentral70 : EqCentral70 := by
  intro α x w hx
  obtain ⟨m, hm⟩ := inv_mulVec_xs α hx
  refine ⟨-(α * m * ∑ σ, ∑ τ, Sc70 x σ τ * w σ * w τ), fun ν hν => ?_⟩
  simp only [rhs7, Γ_central α hx m hm _ _ ν hν, Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_)
  ring

theorem const_of_deriv_zero {f : ℝ → ℝ} (h : ∀ s, HasDerivAt f 0 s) (s : ℝ) : f s = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s 0

theorem eqPlanar70 : EqPlanar70 := by
  refine ⟨fun α x v hm hr hacc hx2 hv2 hL => ?_, ?_⟩
  · choose K hK using fun s => eqCentral70 α (x s) (v s) (hr s)
    have ha : ∀ s (ν : Fin 4), ν ≠ 3 → HasDerivAt (fun s => v s ν) (K s * x s ν) s := fun s ν hν => by
      rw [← hK s ν hν]; exact hacc s ν hν
    have hLd : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → ∀ s,
        HasDerivAt (fun s => x s i * v s j - x s j * v s i) 0 s := fun i j hi hj s => by
      have := ((hm s i).mul (ha s j hj)).sub ((hm s j).mul (ha s i hi))
      refine this.congr_deriv ?_; ring
    have c0 := const_of_deriv_zero (hLd 1 2 (by decide) (by decide))
    have c1 := const_of_deriv_zero (hLd 2 0 (by decide) (by decide))
    have c2 := const_of_deriv_zero (hLd 0 1 (by decide) (by decide))
    intro s
    have e0 := c0 s; have e1 := c1 s; have e2 := c2 s
    simp only [hx2, hv2, mul_zero, zero_mul, sub_self] at e0 e1
    have hz : x s 2 * (x 0 0 * v 0 1 - x 0 1 * v 0 0) = 0 := by
      rw [← e2]
      have : x s 0 * (x s 1 * v s 2 - x s 2 * v s 1) + x s 1 * (x s 2 * v s 0 - x s 0 * v s 2)
          + x s 2 * (x s 0 * v s 1 - x s 1 * v s 0) = 0 := by ring
      rw [e0, e1] at this; linarith
    exact (mul_eq_zero.1 hz).resolve_right hL
  · refine ⟨fun s => ![1, s, s ^ 2, 0], fun s => ![0, 1, 2 * s, 0], fun s ν => ?_, by simp, by simp, by simp,
      1, by simp⟩
    fin_cases ν
    · simpa using hasDerivAt_const s (1 : ℝ)
    · simpa using hasDerivAt_id' s
    · simpa using hasDerivAt_pow 2 s
    · simpa using hasDerivAt_const s (0 : ℝ)

/-! ## Further lemmas -/

/-- Along a motion, dr/ds = (x · v)/r where r ≠ 0 (leg 9's `xv` docstring states it without r ≠ 0). -/
theorem hasDerivAt_rr {x v : ℝ → Pt} (hm : Moves x v) {s : ℝ} (hr : rr (x s) ≠ 0) :
    HasDerivAt (fun s => rr (x s)) (xv (x s) (v s) / rr (x s)) s := by
  have hfun : (fun s => rr (x s)) = fun s => Real.sqrt (x s 0 * x s 0 + x s 1 * x s 1 + x s 2 * x s 2) := by
    funext t; simp only [rr, pow_two]
  have hne : x s 0 * x s 0 + x s 1 * x s 1 + x s 2 * x s 2 ≠ 0 := by
    have := pow_ne_zero 2 hr; rw [rr_sq] at this; simpa only [pow_two] using this
  have h := ((((hm s 0).mul (hm s 0)).add ((hm s 1).mul (hm s 1))).add ((hm s 2).mul (hm s 2))).sqrt hne
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  have hrr : Real.sqrt (x s 0 * x s 0 + x s 1 * x s 1 + x s 2 * x s 2) = rr (x s) := by simp only [rr, pow_two]
  simp only [hrr, xv]
  field_simp
  ring

/-- `xv`'s docstring needs its r ≠ 0: along the motion x = (s, 0, 0, 0), v = (1, 0, 0, 0), r = |s| has no derivative at
s = 0. -/
theorem rr_line_not_differentiable :
    Moves (fun s => ![s, 0, 0, 0]) (fun _ => ![1, 0, 0, 0])
    ∧ ¬ DifferentiableAt ℝ (fun s : ℝ => rr ![s, 0, 0, 0]) 0 := by
  refine ⟨fun s ν => ?_, ?_⟩
  · fin_cases ν
    · simpa using hasDerivAt_id' s
    all_goals simpa using hasDerivAt_const s (0 : ℝ)
  · have e : (fun s : ℝ => rr ![s, 0, 0, 0]) = fun s => |s| := by
      funext s; simp [rr, Real.sqrt_sq_eq_abs]
    rw [e]; exact not_differentiableAt_abs_zero

/-- ds² for (70) at every point and for every dx: g₄₄ dx₄² − |dx|² − α (x · dx)²/r³ (at r = 0 Lean's division makes
both sides those of (4)). -/
theorem quad_g4b (α : ℝ) (x w : Pt) :
    quad (g4b α x) w = (1 - α / rr x) * w 3 ^ 2 - u2 w - α * xv x w ^ 2 / rr x ^ 3 := by
  simp only [quad, Fin.sum_univ_four, g4b, Matrix.of_apply, u2, xv]
  simp
  ring

/-- The rod in every direction: for (70), at every x and every unit space direction n (n₄ = 0), a unit rod d n (ds² =
−1, d > 0) has the coordinate length d = 1/√(1 + α (x·n)²/r³) where 1 + α (x·n)²/r³ > 0; that length is 1 at α = 0 with
first-order part −(x·n)²/(2r³) (−1/2r radial, 0 tangential); and where r ≠ 0, for every α > 0, it is < 1 exactly when
x·n ≠ 0 ("verkürzt, wenn er radial angelegt wird", for the field (70) itself). -/
theorem rod_every_direction (α : ℝ) (x n : Pt) (hn3 : n 3 = 0) (hn : u2 n = 1) :
    (∀ d : ℝ, 0 < d → 0 < 1 + α * xv x n ^ 2 / rr x ^ 3 →
      (quad (g4b α x) (d • n) = -1 ↔ d = 1 / Real.sqrt (1 + α * xv x n ^ 2 / rr x ^ 3)))
    ∧ HasDerivAt (fun α => 1 / Real.sqrt (1 + α * xv x n ^ 2 / rr x ^ 3)) (-(xv x n ^ 2 / rr x ^ 3) / 2) 0
    ∧ (0 < α → rr x ≠ 0 → (1 / Real.sqrt (1 + α * xv x n ^ 2 / rr x ^ 3) < 1 ↔ xv x n ≠ 0)) := by
  refine ⟨fun d hd hc => ?_, ?_, fun hα hr => ?_⟩
  · have e : quad (g4b α x) (d • n) = -((1 + α * xv x n ^ 2 / rr x ^ 3) * d ^ 2) := by
      rw [quad_g4b]
      have hu : u2 (d • n) = d ^ 2 * u2 n := by simp only [u2, Pi.smul_apply, smul_eq_mul]; ring
      have hx : xv x (d • n) = d * xv x n := by simp only [xv, Pi.smul_apply, smul_eq_mul]; ring
      rw [hu, hx, hn, Pi.smul_apply, hn3, smul_zero]
      ring
    rw [e, neg_inj]
    exact pos_root hc hd
  · refine hasDerivAt_inv_sqrt ?_ (by simp)
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (xv x n ^ 2)).div_const (rr x ^ 3) |>.const_add 1
    convert h using 1 <;> simp
  · have hr3 : 0 < rr x ^ 3 := pow_pos (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)) 3
    have hq : 0 ≤ α * xv x n ^ 2 / rr x ^ 3 := div_nonneg (mul_nonneg hα.le (sq_nonneg _)) hr3.le
    have hs : 0 < Real.sqrt (1 + α * xv x n ^ 2 / rr x ^ 3) := Real.sqrt_pos.2 (by linarith)
    rw [div_lt_one hs, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm, Real.sqrt_lt_sqrt_iff zero_le_one]
    constructor
    · intro h h0; rw [h0] at h; simp at h
    · intro h
      have h2 : 0 < xv x n ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
      have := div_pos (mul_pos hα h2) hr3
      linarith

/-- For "Ist die Richtung … gegeben": for every unit space direction n, not only e₂, (73) for (70) holds for γ ≥ 0
exactly when γ = `c5 α x n`, for α ≥ 0 at x with 1 − α/r ≥ 0 (leg 11's `Eq5`). -/
theorem light_every_direction (α γ : ℝ) (x n : Pt) (hn : u2 n = 1) (hα : 0 ≤ α) (h1 : 0 ≤ 1 - α / rr x)
    (hγ : 0 ≤ γ) : quad (g4b α x) (rayVel γ n) = 0 ↔ γ = c5 α x n :=
  (Einstein1915.Nov18.eq5 α x n γ hn hα h1 hγ).1

/-- For (73), the root of `EqGamma822` (iii) is the nonnegative one, which can be 0. At α = r ≠ 0, where 1 − α/r = 0,
√(−g₄₄/g₂₂) is 0, and γ = 0 satisfies (73) along e₂. -/
theorem light_root_zero (x : Pt) (hr : rr x ≠ 0) :
    Real.sqrt (-g4b (rr x) x 3 3 / g4b (rr x) x 1 1) = 0 ∧ quad (g4b (rr x) x) (rayVel 0 e2) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [g4b_33, div_self hr, sub_self, neg_zero, zero_div, Real.sqrt_zero]
  · rw [quad_g4b, div_self hr]; simp [rayVel, u2, xv, e2]

/-- On the sign condition of `EqGamma822` (iii): without 1 − α/r ≥ 0 the root does not give (73). At x = (1, 0, 0), α =
2, √(−g₄₄/g₂₂) = √(−1) is 0 in Lean, but ds² of `rayVel 0 e2` is −1. -/
theorem light_needs_sign :
    Real.sqrt (-g4b 2 (pl 1 0) 3 3 / g4b 2 (pl 1 0) 1 1) = 0 ∧ quad (g4b 2 (pl 1 0)) (rayVel 0 e2) = -1 := by
  have h1 : rr (pl 1 0) = 1 := rr_pl_axis one_pos
  refine ⟨?_, ?_⟩
  · rw [g4b_33, g4b_11, h1]
    exact Real.sqrt_eq_zero'.2 (by simp [xv, e2, pl]; norm_num)
  · rw [quad_g4b, h1]; simp [rayVel, u2, xv, e2, pl]; norm_num

/-- On `Eq74` (ii), which leaves it implicit: for Δ > 0 and the first-order γ, ∂γ/∂x₁ is integrable along the ray (leg
11's `eqDeflection`), as `Eq74` (iii) states for the printed γ. -/
theorem huygens_c5first_integrable (α Δ : ℝ) (hΔ : 0 < Δ) :
    MeasureTheory.Integrable (fun y : ℝ => pd (fun x => c5first α x e2) 0 (pl Δ y)) :=
  (eqDeflection α Δ hΔ).2.1

/-- A static field with h₄₄ = x₁² + x₂² + x₃², every other component 0. -/
noncomputable def hR2 : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if a = 3 ∧ b = 3 then z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 else 0

/-- The first-order clause of `Eq70` (iii) is not automatic. Along leg 37's `gfam h ε` with h₄₄ = r², every other
component 0, the 44 row of (53) with T_{μν} = 0 has the first-order part −3 at every point (−½ Δh₄₄, leg 37's
`EqDelta818`), not 0. -/
theorem row47_first_not_automatic (y : Pt) : HasDerivAt (fun ε => row47 (gfam hR2 ε) y 3 3) (-3) 0 := by
  have e : (fun z => hR2 z 3 3) = fun z : Pt => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by funext z; simp [hR2]
  have e0 : ∀ a b : Fin 4, ¬(a = 3 ∧ b = 3) → (fun z => hR2 z a b) = fun _ => (0 : ℝ) := fun a b h => by
    funext z; simp [hR2, h]
  have hc : ∀ a b, ContDiffAt ℝ 2 (fun z => hR2 z a b) y := fun a b => by
    by_cases h : a = 3 ∧ b = 3
    · obtain ⟨rfl, rfl⟩ := h; rw [e]; fun_prop
    · rw [e0 a b h]; exact contDiffAt_const
  have hs : ∀ (a b : Fin 4) (z : Pt), pd (fun z => hR2 z a b) 3 z = 0 := fun a b z => by
    by_cases h : a = 3 ∧ b = 3
    · obtain ⟨rfl, rfl⟩ := h; rw [e, pd_q]; simp
    · rw [e0 a b h]; simp [pd]
  have h := (eqDelta818 hR2 y hc hs).1
  convert h using 1
  rw [e]
  simp only [lap3, pd2_q 0 (by decide), pd2_q 1 (by decide), pd2_q 2 (by decide)]
  norm_num

/-- Along a motion under (7) for (70) with r ≠ 0 along it, every x_i v_j − x_j v_i (i, j = 1, 2, 3) is constant (the
step of `eqPlanar70`). -/
theorem angmom70 (α : ℝ) (x v : ℝ → Pt) (hm : Moves x v) (hr : ∀ s, rr (x s) ≠ 0)
    (hacc : ∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν) (rhs7 (g4b α) (x s) (v s) ν) s)
    (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) (s : ℝ) :
    x s i * v s j - x s j * v s i = x 0 i * v 0 j - x 0 j * v 0 i := by
  choose K hK using fun s => eqCentral70 α (x s) (v s) (hr s)
  have ha : ∀ s (ν : Fin 4), ν ≠ 3 → HasDerivAt (fun s => v s ν) (K s * x s ν) s := fun s ν hν => by
    rw [← hK s ν hν]; exact hacc s ν hν
  refine const_of_deriv_zero (f := fun s => x s i * v s j - x s j * v s i) (fun s => ?_) s
  have := ((hm s i).mul (ha s j hj)).sub ((hm s j).mul (ha s i hi))
  refine this.congr_deriv ?_; ring

/-- `EqPlanar70` (i) without the non-radial hypothesis. Where x₁v₂ − x₂v₁ = 0 at s = 0, all three x_i v_j − x_j v_i
vanish there and so everywhere (`angmom70`), and then (x₃/r)′ = (x₁(x₁v₃ − x₃v₁) + x₂(x₂v₃ − x₃v₂))/r³ = 0: the motion
stays on its initial line, in the plane. -/
theorem eqPlanar70_all (α : ℝ) (x v : ℝ → Pt) (hm : Moves x v) (hr : ∀ s, rr (x s) ≠ 0)
    (hacc : ∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν) (rhs7 (g4b α) (x s) (v s) ν) s)
    (hx2 : x 0 2 = 0) (hv2 : v 0 2 = 0) : ∀ s, x s 2 = 0 := by
  by_cases hL : x 0 0 * v 0 1 - x 0 1 * v 0 0 ≠ 0
  · exact eqPlanar70.1 α x v hm hr hacc hx2 hv2 hL
  have L02 : ∀ s, x s 0 * v s 2 - x s 2 * v s 0 = 0 := fun s => by
    rw [angmom70 α x v hm hr hacc 0 2 (by decide) (by decide) s, hx2, hv2]; ring
  have L12 : ∀ s, x s 1 * v s 2 - x s 2 * v s 1 = 0 := fun s => by
    rw [angmom70 α x v hm hr hacc 1 2 (by decide) (by decide) s, hx2, hv2]; ring
  have hd : ∀ s, HasDerivAt (fun s => x s 2 / rr (x s)) 0 s := fun s => by
    have h := (hm s 2).div (hasDerivAt_rr hm (hr s)) (hr s)
    refine h.congr_deriv ?_
    have hsq := rr_sq (x s)
    have hr0 := hr s
    simp only [xv]
    field_simp
    linear_combination x s 0 * L02 s + x s 1 * L12 s + v s 2 * hsq
  intro s
  have h := const_of_deriv_zero hd s
  rw [hx2, zero_div, div_eq_zero_iff, or_iff_left (hr s)] at h
  exact h

/-- On `EqPlanar70` (ii), whose body states the control's kinematics only: the curve x = (1, s, s², 0) keeps r ≥ 1 and
obeys (7) for (70) for no α (at s = 0 its acceleration is (0, 0, 2), while the space part of the right side of (7) is a
multiple of x = (1, 0, 0), `eqCentral70`). -/
theorem planar70_control_strict :
    (∀ s : ℝ, 1 ≤ rr ![1, s, s ^ 2, 0])
    ∧ ∀ α : ℝ, ¬ ∀ (s : ℝ) (ν : Fin 4), ν ≠ 3 → HasDerivAt (fun s : ℝ => (![0, 1, 2 * s, 0] : Pt) ν)
        (rhs7 (g4b α) ![1, s, s ^ 2, 0] ![0, 1, 2 * s, 0] ν) s := by
  have hge : ∀ s : ℝ, 1 ≤ rr ![1, s, s ^ 2, 0] := fun s => by
    have h : (1 : ℝ) ≤ 1 ^ 2 + s ^ 2 + (s ^ 2) ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ rr ![1, s, s ^ 2, 0] := by simp only [rr]; exact Real.sqrt_le_sqrt (by simpa using h)
  refine ⟨hge, fun α h => ?_⟩
  obtain ⟨K, hK⟩ := eqCentral70 α ![1, (0 : ℝ), 0 ^ 2, 0] ![0, 1, 2 * 0, 0] (by linarith [hge 0])
  have h1 := h 0 2 (by decide)
  rw [hK 2 (by decide)] at h1
  have h2 : HasDerivAt (fun s : ℝ => (![0, 1, 2 * s, 0] : Pt) 2) 2 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2
  have := h1.unique h2
  norm_num at this

/-! ## Polar coordinates for the orbit

The step from `EqPlanar70` to leg 9's `Polar` hypothesis: a C¹ motion in the plane x₃ = 0 away from the x₃-axis has
polar coordinates, ρ = r and φ = θ₀ + ∫₀ˢ (x₁v₂ − x₂v₁)/r², because (x₁ cos φ + x₂ sin φ)/r and (x₂ cos φ − x₁ sin φ)/r
have the derivative 0. -/

/-- A C¹ curve in the plane x₃ = 0 that avoids the x₃-axis has polar coordinates in the sense of leg 9's `Polar`:
ρ = r and φ = θ₀ + ∫₀ˢ (x₁v₂ − x₂v₁)/r², θ₀ the angle of the start. -/
theorem polar_of_plane (x v : ℝ → Pt) (hm : Moves x v) (hv : ∀ ν : Fin 4, ν ≠ 3 → Continuous fun s => v s ν)
    (hr : ∀ s, rr (x s) ≠ 0) (hz : ∀ s, x s 2 = 0) :
    ∃ ρ φ dρ dφ : ℝ → ℝ, Polar x ρ φ dρ dφ := by
  have hxc : ∀ ν, Continuous fun s => x s ν := fun ν =>
    continuous_iff_continuousAt.2 fun s => (hm s ν).continuousAt
  have hρc : Continuous fun s => rr (x s) := continuous_rr.comp (continuous_pi hxc)
  have hsq : ∀ s, rr (x s) ^ 2 = x s 0 ^ 2 + x s 1 ^ 2 := fun s => by rw [rr_sq, hz]; ring
  have hpos : ∀ s, 0 < rr (x s) := fun s => lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (hr s))
  set f : ℝ → ℝ := fun t => (x t 0 * v t 1 - x t 1 * v t 0) / rr (x t) ^ 2 with hf
  have hfc : Continuous f :=
    Continuous.div (((hxc 0).mul (hv 1 (by decide))).sub ((hxc 1).mul (hv 0 (by decide)))) (hρc.pow 2)
      (fun t => pow_ne_zero 2 (hr t))
  set θ₀ : ℝ := Complex.arg ⟨x 0 0, x 0 1⟩ with hθ
  set φ : ℝ → ℝ := fun s => θ₀ + ∫ t in (0 : ℝ)..s, f t with hφdef
  have hφ : ∀ s, HasDerivAt φ (f s) s := fun s =>
    ((hfc.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add θ₀
  set g : ℝ → ℝ := fun s => (x s 0 * v s 0 + x s 1 * v s 1 + x s 2 * v s 2) / rr (x s) with hg
  have hρ : ∀ s, HasDerivAt (fun s => rr (x s)) (g s) s := fun s => hasDerivAt_rr hm (hr s)
  -- C = (x₁ cos φ + x₂ sin φ)/r and S = (x₂ cos φ − x₁ sin φ)/r are constant
  have hC : ∀ s, HasDerivAt (fun s => (x s 0 * Real.cos (φ s) + x s 1 * Real.sin (φ s)) / rr (x s)) 0 s := by
    intro s
    have h := (((hm s 0).mul (hφ s).cos).add ((hm s 1).mul (hφ s).sin)).div (hρ s) (hr s)
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    have h2 := hz s
    have hq := hsq s
    have hr0 := hr s
    simp only [hf, hg, h2]
    field_simp
    linear_combination (Real.cos (φ s) * v s 0 + Real.sin (φ s) * v s 1) * hq
  have hS : ∀ s, HasDerivAt (fun s => (x s 1 * Real.cos (φ s) - x s 0 * Real.sin (φ s)) / rr (x s)) 0 s := by
    intro s
    have h := (((hm s 1).mul (hφ s).cos).sub ((hm s 0).mul (hφ s).sin)).div (hρ s) (hr s)
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    have h2 := hz s
    have hq := hsq s
    have hr0 := hr s
    simp only [hf, hg, h2]
    field_simp
    linear_combination (Real.cos (φ s) * v s 1 - Real.sin (φ s) * v s 0) * hq
  have hφ0 : φ 0 = θ₀ := by simp [hφdef]
  have hz0 : (⟨x 0 0, x 0 1⟩ : ℂ) ≠ 0 := by
    intro h0
    have h1 : x 0 0 = 0 := congrArg Complex.re h0
    have h2 : x 0 1 = 0 := congrArg Complex.im h0
    exact hr 0 (by simp [rr, h1, h2, hz 0])
  have hn : ‖(⟨x 0 0, x 0 1⟩ : ℂ)‖ = rr (x 0) := by
    simp [Complex.norm_def, Complex.normSq_mk, rr, hz 0, pow_two]
  have hc0 : Real.cos θ₀ = x 0 0 / rr (x 0) := by rw [hθ, Complex.cos_arg hz0, hn]
  have hs0 : Real.sin θ₀ = x 0 1 / rr (x 0) := by rw [hθ, Complex.sin_arg, hn]
  have C0 : (x 0 0 * Real.cos (φ 0) + x 0 1 * Real.sin (φ 0)) / rr (x 0) = 1 := by
    have hq := hsq 0
    have hr0 := hr 0
    rw [hφ0, hc0, hs0]
    field_simp
    linear_combination -hq
  have S0 : (x 0 1 * Real.cos (φ 0) - x 0 0 * Real.sin (φ 0)) / rr (x 0) = 0 := by
    rw [hφ0, hc0, hs0]
    field_simp
    ring
  refine ⟨fun s => rr (x s), φ, g, f, fun s => ?_⟩
  have Cs := (const_of_deriv_zero hC s).trans C0
  have Ss := (const_of_deriv_zero hS s).trans S0
  have hr0 := hr s
  rw [div_eq_one_iff_eq hr0] at Cs
  rw [div_eq_zero_iff, or_iff_left hr0] at Ss
  have hcs := Real.cos_sq_add_sin_sq (φ s)
  refine ⟨?_, ?_, hz s, hpos s, hρ s, hφ s⟩
  · linear_combination Real.cos (φ s) * Cs - Real.sin (φ s) * Ss - x s 0 * hcs
  · linear_combination Real.sin (φ s) * Cs + Real.cos (φ s) * Ss - x s 1 * hcs

/-- For (70): a motion under (7) with r ≠ 0 along it that starts in the plane x₃ = 0 with its velocity in that plane
has polar coordinates (leg 9's `Polar`), radial or not (`eqPlanar70_all`), so legs 9–10 need no planarity
hypothesis. -/
theorem polar_of_motion70 (α : ℝ) (x v : ℝ → Pt) (hm : Moves x v) (hr : ∀ s, rr (x s) ≠ 0)
    (hacc : ∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν) (rhs7 (g4b α) (x s) (v s) ν) s)
    (hx2 : x 0 2 = 0) (hv2 : v 0 2 = 0) :
    ∃ ρ φ dρ dφ : ℝ → ℝ, Polar x ρ φ dρ dφ :=
  polar_of_plane x v hm (fun ν hν => continuous_iff_continuousAt.2 fun s => (hacc s ν hν).continuousAt) hr
    (eqPlanar70_all α x v hm hr hacc hx2 hv2)

end Einstein1916.Grundlage
