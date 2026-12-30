import EinsteinFormal.EinsteinRosen1935.Static76d

/-!
# Bridges in static spherically symmetric fields: lemmas for legs 76d and 76e

The change of variable `r = ρ(u)` in `ds² = −A dr² − B (dθ² + sin²θ dφ²) + C dt²`, and the equations without denominators at a place where `C = 0`.
-/

set_option autoImplicit false

namespace Einstein1935.EinsteinRosen

open Matrix Finset Filter Topology
open EinsteinFormal.Core

lemma an_static {A B C : ℝ → ℝ} (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) (hC : ContDiff ℝ ⊤ C) (x : Point 4) (μ ν : Fin 4) :
    ContDiffAt ℝ ⊤ (fun z => gStatic A B C z μ ν) x := by
  have p : ∀ i : Fin 4, ContDiff ℝ ⊤ fun z : Point 4 => z i := fun i => contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i
  have hA' := (hA.comp (p 0)).neg
  have hB' := (hB.comp (p 0)).neg
  have hC' := hC.comp (p 0)
  have hS' := ((hB.comp (p 0)).mul ((Real.contDiff_sin.comp (p 1)).pow 2)).neg
  have h0 : ContDiff ℝ ⊤ fun _ : Point 4 => (0 : ℝ) := contDiff_const
  refine ContDiff.contDiffAt ?_
  fin_cases μ <;> fin_cases ν <;> first | exact hA' | exact hB' | exact hC' | exact hS' | (simpa [gStatic, Matrix.diagonal] using h0)

lemma an_pot {P : ℝ → ℝ} (hP : ContDiff ℝ ⊤ P) (x : Point 4) (μ : Fin 4) : ContDiffAt ℝ ⊤ (fun z => potStatic P z μ) x := by
  have hP' := hP.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))
  have h0 : ContDiff ℝ ⊤ fun _ : Point 4 => (0 : ℝ) := contDiff_const
  refine ContDiff.contDiffAt ?_
  fin_cases μ <;> first | exact h0 | exact hP'

/-- The equations without denominators at every point, from (6) and `R_ik = κ T_ik` at the points with `u ≠ 0` and `sin θ ≠ 0`. -/
lemma bridge_all (κ : ℝ) {A B C P : ℝ → ℝ} (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) (hC : ContDiff ℝ ⊤ C) (hP : ContDiff ℝ ⊤ P)
    (hA0 : ∀ u, A u ≠ 0) (hB0 : ∀ u, B u ≠ 0) (hC0 : ∀ u, C u = 0 ↔ u = 0)
    (heq : ∀ z : Point 4, z 0 ≠ 0 → Real.sin (z 1) ≠ 0 → (∀ μ, maxwellDiv (gStatic A B C) (potStatic P) z μ = 0) ∧
      ∀ i k, ricci (gStatic A B C) z i k = κ * emTensor (gStatic A B C) (potStatic P) z i k) (x : Point 4) :
    (∀ μ ν : Fin 4, ContDiffAt ℝ ⊤ (fun z => gStatic A B C z μ ν) x) ∧ (∀ μ : Fin 4, ContDiffAt ℝ ⊤ (fun z => potStatic P z μ) x) ∧
    (∀ μ : Fin 4, maxwellStar (gStatic A B C) (potStatic P) x μ = 0) ∧
    (∀ i k : Fin 4, fieldStarSign κ (gStatic A B C) (potStatic P) x i k = 0) ∧
    (x 0 = 0 → gStatic A B C x 3 3 = 0 ∧ (gStatic A B C x).det = 0) := by
  have hiff : ∀ z : Point 4, (gStatic A B C z).det ≠ 0 ↔ z 0 ≠ 0 ∧ Real.sin (z 1) ≠ 0 := fun z => by
    rw [det_gStatic]; simp [hA0, hB0, hC0]
  have hop : IsOpen {z : Point 4 | z 0 ≠ 0} := isOpen_ne.preimage (continuous_apply 0)
  have hfr : ∃ᶠ z in 𝓝 x, (gStatic A B C z).det ≠ 0 :=
    (mem_closure_iff_frequently.1 ((dense_ne 0).inter_of_isOpen_left dense_sin hop x)).mono fun z hz => (hiff z).2 hz
  have h := star_zero_em κ (g := gStatic A B C) (φ := potStatic P) (x := x) (fun μ ν => (an_static hA hB hC x μ ν).of_le le_top)
    (fun μ => (an_pot hP x μ).of_le le_top) (Eventually.of_forall fun z hz => heq z ((hiff z).1 hz).1 ((hiff z).1 hz).2) hfr
  refine ⟨an_static hA hB hC x, an_pot hP x, h.1, h.2, fun hx => ⟨?_, ?_⟩⟩
  · simp [gStatic, hx, (hC0 0).2 rfl]
  · by_contra hne; exact ((hiff x).1 hne).1 hx

lemma pull_static (A B C ρ : ℝ → ℝ) (d : ℝ) (x : Point 4) :
    (radialJac d)ᵀ * gStatic A B C (radialMap ρ x) * radialJac d
      = Matrix.diagonal ![-(d ^ 2 * A (ρ (x 0))), -B (ρ (x 0)), -(B (ρ (x 0)) * Real.sin (x 1) ^ 2), C (ρ (x 0))] := by
  rw [radialJac, gStatic, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [radialMap]
  ring

lemma d_shift (k u : ℝ) : HasDerivAt (fun u : ℝ => k + u ^ 2) (2 * u) u := by
  convert (hasDerivAt_const u k).add ((hasDerivAt_id' u).pow 2) using 1; ring

lemma pot_radial (P ρ : ℝ → ℝ) (x : Point 4) : potStatic P (radialMap ρ x) = potStatic (fun u => P (ρ u)) x := by
  funext i; fin_cases i <;> simp [potStatic, radialMap]

/-- The metric and potential with `r = a + u²`, where `a` and `a − b` are the zeros of `1 − 2m/r − κε²/2r²`, `κε² = 2ab − 2a²`: (6) and
`R_ik = κ T_ik` hold where `u ≠ 0` and `sin θ ≠ 0`. -/
lemma eqs_seam {a b κ ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hE : κ * ε ^ 2 = 2 * a * b - 2 * a ^ 2) (z : Point 4) (hu : z 0 ≠ 0)
    (hs : Real.sin (z 1) ≠ 0) :
    let g := gStatic (fun u => 4 * (a + u ^ 2) ^ 2 / (b + u ^ 2)) (fun u => (a + u ^ 2) ^ 2) (fun u => u ^ 2 * (b + u ^ 2) / (a + u ^ 2) ^ 2)
    let φ := potStatic fun u => ε / (a + u ^ 2)
    (∀ μ, maxwellDiv g φ z μ = 0) ∧ ∀ i k, ricci g z i k = κ * emTensor g φ z i k := by
  intro g φ
  have hr : ∀ u : ℝ, a + u ^ 2 ≠ 0 := fun u => by positivity
  have hq : ∀ u : ℝ, b + u ^ 2 ≠ 0 := fun u => by positivity
  have dr : ∀ u : ℝ, HasDerivAt (fun u : ℝ => a + u ^ 2) (2 * u) u := d_shift a
  have dq : ∀ u : ℝ, HasDerivAt (fun u : ℝ => b + u ^ 2) (2 * u) u := d_shift b
  have di : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u) 1 u := fun u => hasDerivAt_id' u
  have hS : SData (fun u => 4 * (a + u ^ 2) ^ 2 / (b + u ^ 2)) (fun u => (a + u ^ 2) ^ 2) (fun u => u ^ 2 * (b + u ^ 2) / (a + u ^ 2) ^ 2)
      (fun u => 8 * u * (a + u ^ 2) * (2 * (b + u ^ 2) - (a + u ^ 2)) / (b + u ^ 2) ^ 2) (fun u => 4 * u * (a + u ^ 2))
      (fun u => 2 * u * ((b + 2 * u ^ 2) * (a + u ^ 2) - 2 * u ^ 2 * (b + u ^ 2)) / (a + u ^ 2) ^ 3)
      (((8 * (a + z 0 ^ 2) * (2 * (b + z 0 ^ 2) - (a + z 0 ^ 2)) + 16 * z 0 ^ 2 * (2 * (b + z 0 ^ 2) - (a + z 0 ^ 2))
        + 16 * z 0 ^ 2 * (a + z 0 ^ 2)) * (b + z 0 ^ 2) - 32 * z 0 ^ 2 * (a + z 0 ^ 2) * (2 * (b + z 0 ^ 2) - (a + z 0 ^ 2))) / (b + z 0 ^ 2) ^ 3)
      (4 * (a + z 0 ^ 2) + 8 * z 0 ^ 2)
      (((2 * ((b + 2 * z 0 ^ 2) * (a + z 0 ^ 2) - 2 * z 0 ^ 2 * (b + z 0 ^ 2))
        + 2 * z 0 * (4 * z 0 * (a + z 0 ^ 2) + 2 * z 0 * (b + 2 * z 0 ^ 2) - 4 * z 0 * (b + z 0 ^ 2) - 4 * z 0 ^ 3)) * (a + z 0 ^ 2)
        - 12 * z 0 ^ 2 * ((b + 2 * z 0 ^ 2) * (a + z 0 ^ 2) - 2 * z 0 ^ 2 * (b + z 0 ^ 2))) / (a + z 0 ^ 2) ^ 4) z :=
    { dA := Eventually.of_forall fun s => by
        convert (((dr s).pow 2).const_mul 4).div (dq s) (hq s) using 1
        have := hq s; simp only [Pi.pow_apply]; field_simp; ring
      dB := Eventually.of_forall fun s => by
        convert (dr s).pow 2 using 1; ring
      dC := Eventually.of_forall fun s => by
        convert (((di s).pow 2).mul (dq s)).div ((dr s).pow 2) (pow_ne_zero 2 (hr s)) using 1
        have := hr s; simp only [Pi.pow_apply, Pi.mul_apply]; field_simp; ring
      dA1 := by
        have h1 := (((di (z 0)).const_mul 8).mul (dr (z 0))).mul (((dq (z 0)).const_mul 2).sub (dr (z 0)))
        convert h1.div ((dq (z 0)).pow 2) (pow_ne_zero 2 (hq (z 0))) using 1
        have := hq (z 0); simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]; field_simp; ring
      dB1 := by
        convert ((di (z 0)).const_mul 4).mul (dr (z 0)) using 1; ring
      dC1 := by
        have d2 : HasDerivAt (fun u : ℝ => b + 2 * u ^ 2) (4 * z 0) (z 0) := by
          convert (hasDerivAt_const (z 0) b).add (((di (z 0)).pow 2).const_mul 2) using 1; ring
        have d3 : HasDerivAt (fun u : ℝ => 2 * u ^ 2) (4 * z 0) (z 0) := by
          convert ((di (z 0)).pow 2).const_mul 2 using 1; ring
        have h1 := ((di (z 0)).const_mul 2).mul ((d2.mul (dr (z 0))).sub (d3.mul (dq (z 0))))
        convert h1.div ((dr (z 0)).pow 3) (pow_ne_zero 3 (hr (z 0))) using 1
        have := hr (z 0); simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]; field_simp; ring
      hA := div_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 (hr _))) (hq _)
      hB := pow_ne_zero 2 (hr _)
      hC := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (hq _)) (pow_ne_zero 2 (hr _))
      hs := hs }
  have dP : ∀ u : ℝ, HasDerivAt (fun u => ε / (a + u ^ 2)) (-(2 * ε * u) / (a + u ^ 2) ^ 2) u := fun u => by
    have := hr u
    convert (hasDerivAt_const u ε).div (dr u) this using 1; field_simp; ring
  have dP1 : HasDerivAt (fun u => -(2 * ε * u) / (a + u ^ 2) ^ 2) (-(2 * ε) / (a + z 0 ^ 2) ^ 2 + 8 * ε * z 0 ^ 2 / (a + z 0 ^ 2) ^ 3) (z 0) := by
    have := hr (z 0)
    convert ((di (z 0)).const_mul (2 * ε)).neg.div ((dr (z 0)).pow 2) (pow_ne_zero 2 this) using 1
    simp only [Pi.pow_apply, Pi.neg_apply]; field_simp; ring
  have h0 := hr (z 0)
  have h1 := hq (z 0)
  have e6 : ∀ y : ℝ, κ * ((-(2 * ε * z 0) / (a + z 0 ^ 2) ^ 2) ^ 2 / y) = 4 * (2 * a * b - 2 * a ^ 2) * z 0 ^ 2 / (a + z 0 ^ 2) ^ 4 / y := fun y => by
    rw [← hE]; field_simp; ring
  have e7 : ∀ y w : ℝ, κ * (w * (-(2 * ε * z 0) / (a + z 0 ^ 2) ^ 2) ^ 2 / y)
      = w * (4 * (2 * a * b - 2 * a ^ 2) * z 0 ^ 2 / (a + z 0 ^ 2) ^ 4) / y := fun y w => by
    rw [← hE]; field_simp; ring
  constructor
  · refine hS.maxwell (Eventually.of_forall dP) dP1 ?_
    field_simp; ring
  · intro i k
    have h := hS.einstein (P := fun u => ε / (a + u ^ 2)) (κ := κ) (dP (z 0)) ?_ ?_ ?_ i k
    · exact h
    · rw [e6]; field_simp; ring
    · rw [e7]; field_simp; ring
    · rw [e6]; field_simp; ring

end Einstein1935.EinsteinRosen
