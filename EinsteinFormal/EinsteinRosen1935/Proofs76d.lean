import EinsteinFormal.EinsteinRosen1935.Statements76d
import EinsteinFormal.EinsteinRosen1935.Bridge76d

/-!
# Proofs for Einstein & Rosen (1935), § 3: combined field, electricity, leg 76d

* `eqElectricEnergyTensor1935`
* `eqChargedSolution1935`
* `eqChargedBridge1935`
-/

set_option autoImplicit false

namespace Einstein1935.EinsteinRosen

open Matrix Finset Filter Topology
open EinsteinFormal.Core

/-! ## 1. The energy tensor (7) and the equations (9) -/

private lemma trace_em (g : MetricField 4) (φ : Point 4 → Fin 4 → ℝ) (x : Point 4) (hsym : ∀ i k : Fin 4, g x i k = g x k i)
    (hd : (g x).det ≠ 0) : ∑ i : Fin 4, ∑ k : Fin 4, invMetric g x i k * emTensor g φ x i k = 0 := by
  set F := fieldTensor φ x
  set h := invMetric g x with hh
  have h4 : ∑ i : Fin 4, ∑ k : Fin 4, h i k * g x i k = 4 := by
    have hm : h * g x = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd)
    have : ∀ i, ∑ k, h i k * g x i k = 1 := by
      intro i
      have e := congrFun (congrFun hm i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
      rw [← e]
      exact Finset.sum_congr rfl fun k _ => by rw [hsym i k]
    simp [this]
  have hp : ∑ i : Fin 4, ∑ k : Fin 4, h i k * fieldProd h F i k = fieldSq h F := by
    simp only [fieldProd, fieldSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_congr rfl fun β _ => by ring
  have e : ∀ i k, h i k * emTensor g φ x i k = 1 / 4 * fieldSq h F * (h i k * g x i k) - h i k * fieldProd h F i k := by
    intro i k; simp only [emTensor]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, h4, hp]
  ring

private lemma inv_mink (x : Point 4) : invMetric minkowskiEinstein x = Matrix.diagonal ![-1, -1, -1, 1] := by
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  rw [minkowskiEinstein, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem eqElectricEnergyTensor1935 : EqElectricEnergyTensor1935 := by
  refine ⟨fun φ x => ?_, fun g φ x hsym hd => trace_em g φ x hsym hd,
    fun n g φ x hg hd => ⟨maxwell_eq g φ hd, field_eq φ hg hd⟩⟩
  have ha : ∀ i k, fieldTensor φ x k i = -fieldTensor φ x i k := by intro i k; simp [fieldTensor]
  have h0 : ∀ i, fieldTensor φ x i i = 0 := by intro i; simp [fieldTensor]
  simp only [emTensor, fieldSq, fieldProd, inv_mink]
  simp [Fin.sum_univ_four, Matrix.diagonal, minkowskiEinstein, h0, ha 0 1, ha 0 2, ha 0 3, ha 1 2, ha 1 3, ha 2 3]
  ring

/-! ## 2. The solution (8) -/

private lemma d_factor (m q : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (chargeFactor m q) (2 * m / s ^ 2 + q / s ^ 3) s ∧
    HasDerivAt (fun s => 2 * m / s ^ 2 + q / s ^ 3) (-(4 * m / s ^ 3) - 3 * q / s ^ 4) s := by
  have hi := hasDerivAt_id' s
  constructor
  · unfold chargeFactor
    convert ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_const s (2 * m)).div hi hs)).sub
      ((hasDerivAt_const s q).div ((hi.pow 2).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs))) using 1
    simp only [Pi.pow_apply]; field_simp; ring
  · convert ((hasDerivAt_const s (2 * m)).div (hi.pow 2) (pow_ne_zero 2 hs)).add
      ((hasDerivAt_const s q).div (hi.pow 3) (pow_ne_zero 3 hs)) using 1
    simp only [Pi.pow_apply]; field_simp; ring

private lemma sdata_charge (m q : ℝ) (x : Point 4) (hr : x 0 ≠ 0) (hf : chargeFactor m q (x 0) ≠ 0) (hs : Real.sin (x 1) ≠ 0) :
    SData (fun r => 1 / chargeFactor m q r) (fun r => r ^ 2) (chargeFactor m q)
      (fun s => -(2 * m / s ^ 2 + q / s ^ 3) / chargeFactor m q s ^ 2) (fun s => 2 * s) (fun s => 2 * m / s ^ 2 + q / s ^ 3)
      ((-(-(4 * m / x 0 ^ 3) - 3 * q / x 0 ^ 4) * chargeFactor m q (x 0)
        + 2 * (2 * m / x 0 ^ 2 + q / x 0 ^ 3) ^ 2) / chargeFactor m q (x 0) ^ 3)
      2 (-(4 * m / x 0 ^ 3) - 3 * q / x 0 ^ 4) x where
  dA := by
    have h1 : ∀ᶠ s in 𝓝 (x 0), s ≠ 0 := isOpen_ne.mem_nhds hr
    have h2 : ∀ᶠ s in 𝓝 (x 0), chargeFactor m q s ≠ 0 := (d_factor m q hr).1.continuousAt.eventually_ne hf
    filter_upwards [h1, h2] with s h1 h2
    convert (hasDerivAt_const s (1 : ℝ)).div (d_factor m q h1).1 h2 using 1
    ring
  dB := Eventually.of_forall fun s => by convert (hasDerivAt_id' s).pow 2 using 1; ring
  dC := by
    have h1 : ∀ᶠ s in 𝓝 (x 0), s ≠ 0 := isOpen_ne.mem_nhds hr
    filter_upwards [h1] with s h1 using (d_factor m q h1).1
  dA1 := by
    convert (d_factor m q hr).2.neg.div ((d_factor m q hr).1.pow 2) (pow_ne_zero 2 hf) using 1
    simp only [Pi.pow_apply, Pi.neg_apply]; field_simp; ring
  dB1 := by simpa using (hasDerivAt_id' (x 0)).const_mul 2
  dC1 := (d_factor m q hr).2
  hA := one_div_ne_zero hf
  hB := pow_ne_zero 2 hr
  hC := hf
  hs := hs

private lemma d_pot (ε : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun r => ε / r) (-(ε / s ^ 2)) s ∧ HasDerivAt (fun r => -(ε / r ^ 2)) (2 * ε / s ^ 3) s := by
  have hi := hasDerivAt_id' s
  constructor
  · convert (hasDerivAt_const s ε).div hi hs using 1; ring
  · convert ((hasDerivAt_const s ε).div (hi.pow 2) (pow_ne_zero 2 hs)).neg using 1; simp only [Pi.pow_apply]; field_simp; ring

private lemma charge_eqs (m ε κ : ℝ) (x : Point 4) (hr : x 0 ≠ 0) (hf : chargeFactor m (κ * ε ^ 2) (x 0) ≠ 0)
    (hs : Real.sin (x 1) ≠ 0) :
    (∀ μ : Fin 4, maxwellDiv (gCharge m (κ * ε ^ 2)) (potCharge ε) x μ = 0) ∧
    (∀ i k : Fin 4, einsteinTensor (gCharge m (κ * ε ^ 2)) x i k = κ * emTensor (gCharge m (κ * ε ^ 2)) (potCharge ε) x i k) := by
  have hS := sdata_charge m (κ * ε ^ 2) x hr hf hs
  have hP : ∀ᶠ s in 𝓝 (x 0), HasDerivAt (fun r => ε / r) (-(ε / s ^ 2)) s := by
    have h1 : ∀ᶠ s in 𝓝 (x 0), s ≠ 0 := isOpen_ne.mem_nhds hr
    filter_upwards [h1] with s h1 using (d_pot ε h1).1
  have hfe : chargeFactor m (κ * ε ^ 2) (x 0) = 1 - 2 * m / x 0 - κ * ε ^ 2 / (2 * x 0 ^ 2) := rfl
  have hR : ∀ i k : Fin 4, ricci (gCharge m (κ * ε ^ 2)) x i k = κ * emTensor (gCharge m (κ * ε ^ 2)) (potCharge ε) x i k := by
    refine hS.einstein (P := fun r => ε / r) hP.self_of_nhds ?_ ?_ ?_
    · generalize chargeFactor m (κ * ε ^ 2) (x 0) = f at *
      field_simp; ring
    · generalize hF : chargeFactor m (κ * ε ^ 2) (x 0) = f at *
      field_simp
      rw [hfe]; field_simp; ring
    · generalize chargeFactor m (κ * ε ^ 2) (x 0) = f at *
      field_simp; ring
  have hsym : ∀ i k : Fin 4, gCharge m (κ * ε ^ 2) x i k = gCharge m (κ * ε ^ 2) x k i := by
    intro i k; by_cases h : i = k
    · rw [h]
    · simp [gCharge, gStatic, Matrix.diagonal, h, Ne.symm h]
  have hd : (gCharge m (κ * ε ^ 2) x).det ≠ 0 := by
    rw [gCharge, det_gStatic]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero hS.hA (pow_ne_zero 2 hS.hB)) hS.hC) (pow_ne_zero 2 hs))
  have hscal : ricciScalar (gCharge m (κ * ε ^ 2)) x = 0 := by
    have h := trace_em (gCharge m (κ * ε ^ 2)) (potCharge ε) x hsym hd
    simp only [ricciScalar, hR]
    calc _ = κ * ∑ i : Fin 4, ∑ k : Fin 4, invMetric (gCharge m (κ * ε ^ 2)) x i k
          * emTensor (gCharge m (κ * ε ^ 2)) (potCharge ε) x i k := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [h, mul_zero]
  refine ⟨hS.maxwell hP (d_pot ε hr).2 ?_, fun i k => by rw [einsteinTensor, hscal, hR]; ring⟩
  generalize chargeFactor m (κ * ε ^ 2) (x 0) = f at *
  field_simp; ring

private lemma factor_ge {m ε r : ℝ} (hr : r ≠ 0) :
    (ε ^ 2 / 2 - m ^ 2) / r ^ 2 ≤ chargeFactor m (-ε ^ 2) r := by
  have e : chargeFactor m (-ε ^ 2) r - (ε ^ 2 / 2 - m ^ 2) / r ^ 2 = (1 - m / r) ^ 2 := by unfold chargeFactor; field_simp; ring
  nlinarith [sq_nonneg (1 - m / r)]

theorem eqChargedSolution1935 : EqChargedSolution1935 := by
  refine ⟨fun m ε x hr hf hs => ?_, fun m ε x hr hf hs => ?_, fun m ε h => ⟨fun r hr => ?_, ?_⟩⟩
  · have := charge_eqs m ε 1 x hr (by simpa using hf) hs
    simpa using this
  · have := charge_eqs m ε (-1) x hr (by simpa using hf) hs
    simpa using this
  · exact lt_of_lt_of_le (div_pos (by linarith) (by positivity)) (factor_ge hr.ne')
  · have hk : 0 < ε ^ 2 / 2 - m ^ 2 := by linarith
    have ht : Tendsto (fun r : ℝ => (ε ^ 2 / 2 - m ^ 2) / r ^ 2) (𝓝[>] 0) atTop := by
      have h2 : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (continuous_pow 2 (M := ℝ)).tendsto 0
          simpa using this.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        · filter_upwards [self_mem_nhdsWithin] with r hr using pow_pos (Set.mem_Ioi.1 hr) 2
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hk
    refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards [self_mem_nhdsWithin] with r hr using factor_ge (ne_of_gt hr)

/-! ## 3. The bridges -/

/-- (9) at every point, from the equations at the points with `u ≠ 0` and `sin θ ≠ 0`. -/
private lemma bridge_nine {A B C P : ℝ → ℝ} (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) (hC : ContDiff ℝ ⊤ C) (hP : ContDiff ℝ ⊤ P)
    (hA0 : ∀ u, A u ≠ 0) (hB0 : ∀ u, B u ≠ 0) (hC0 : ∀ u, C u = 0 ↔ u = 0)
    (heq : ∀ z : Point 4, z 0 ≠ 0 → Real.sin (z 1) ≠ 0 → (∀ μ, maxwellDiv (gStatic A B C) (potStatic P) z μ = 0) ∧
      ∀ i k, ricci (gStatic A B C) z i k = 1 * emTensor (gStatic A B C) (potStatic P) z i k) (x : Point 4) :
    (∀ μ ν : Fin 4, ContDiffAt ℝ ⊤ (fun z => gStatic A B C z μ ν) x) ∧ (∀ μ : Fin 4, ContDiffAt ℝ ⊤ (fun z => potStatic P z μ) x) ∧
    (∀ μ : Fin 4, maxwellStar (gStatic A B C) (potStatic P) x μ = 0) ∧
    (∀ i k : Fin 4, fieldStar (gStatic A B C) (potStatic P) x i k = 0) ∧
    (x 0 = 0 → gStatic A B C x 3 3 = 0 ∧ (gStatic A B C x).det = 0) := by
  simpa only [fieldStarSign_one] using bridge_all 1 hA hB hC hP hA0 hB0 hC0 heq x

private lemma d_shift' (k u : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2 + k) (2 * u) u := by
  convert ((hasDerivAt_id' u).pow 2).add_const k using 1; ring

/-! ### The bridge (8a) -/

private lemma root_pos {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) : 0 < u ^ 2 + ε ^ 2 / 2 := by positivity

private lemma d_root {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 + ε ^ 2 / 2)) (u / Real.sqrt (u ^ 2 + ε ^ 2 / 2)) u := by
  convert (d_shift' (ε ^ 2 / 2) u).sqrt (root_pos hε u).ne' using 1
  field_simp

private lemma eqs_charge0 {ε : ℝ} (hε : ε ≠ 0) (z : Point 4) (hu : z 0 ≠ 0) (hs : Real.sin (z 1) ≠ 0) :
    (∀ μ, maxwellDiv (gCharge0 ε) (potCharge0 ε) z μ = 0) ∧
      ∀ i k, ricci (gCharge0 ε) z i k = 1 * emTensor (gCharge0 ε) (potCharge0 ε) z i k := by
  have hk : ∀ u : ℝ, 2 * u ^ 2 + ε ^ 2 ≠ 0 := fun u => by positivity
  have dk : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 2 * u ^ 2 + ε ^ 2) (4 * u) u := fun u => by
    convert (((hasDerivAt_id' u).pow 2).const_mul 2).add_const (ε ^ 2) using 1; ring
  have dn : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 2 * u ^ 2) (4 * u) u := fun u => by
    convert ((hasDerivAt_id' u).pow 2).const_mul 2 using 1; ring
  have hS : SData (fun _ => 1) (fun u => u ^ 2 + ε ^ 2 / 2) (fun u => 2 * u ^ 2 / (2 * u ^ 2 + ε ^ 2)) (fun _ => 0) (fun u => 2 * u)
      (fun u => 4 * ε ^ 2 * u / (2 * u ^ 2 + ε ^ 2) ^ 2) 0 2
      ((4 * ε ^ 2 * (2 * z 0 ^ 2 + ε ^ 2) - 32 * ε ^ 2 * z 0 ^ 2) / (2 * z 0 ^ 2 + ε ^ 2) ^ 3) z :=
    { dA := Eventually.of_forall fun s => hasDerivAt_const s 1
      dB := Eventually.of_forall fun s => d_shift' (ε ^ 2 / 2) s
      dC := Eventually.of_forall fun s => by
        convert (dn s).div (dk s) (hk s) using 1; have := hk s; field_simp; ring
      dA1 := hasDerivAt_const _ 0
      dB1 := by simpa using (hasDerivAt_id' (z 0)).const_mul 2
      dC1 := by
        have := hk (z 0)
        convert ((hasDerivAt_id' (z 0)).const_mul (4 * ε ^ 2)).div ((dk (z 0)).pow 2) (pow_ne_zero 2 this) using 1
        simp only [Pi.pow_apply]; field_simp; ring
      hA := one_ne_zero
      hB := (root_pos hε _).ne'
      hC := div_ne_zero (by positivity) (hk _)
      hs := hs }
  have hR : ∀ u : ℝ, Real.sqrt (u ^ 2 + ε ^ 2 / 2) ≠ 0 := fun u => (Real.sqrt_pos.2 (root_pos hε u)).ne'
  have hR2 : ∀ u : ℝ, Real.sqrt (u ^ 2 + ε ^ 2 / 2) ^ 2 = u ^ 2 + ε ^ 2 / 2 := fun u => Real.sq_sqrt (root_pos hε u).le
  have dP : ∀ u : ℝ, HasDerivAt (fun u => ε / Real.sqrt (u ^ 2 + ε ^ 2 / 2)) (-(ε * u) / Real.sqrt (u ^ 2 + ε ^ 2 / 2) ^ 3) u := fun u => by
    have := hR u
    convert (hasDerivAt_const u ε).div (d_root hε u) this using 1; field_simp; ring
  have dP1 : HasDerivAt (fun u => -(ε * u) / Real.sqrt (u ^ 2 + ε ^ 2 / 2) ^ 3)
      (-ε / Real.sqrt (z 0 ^ 2 + ε ^ 2 / 2) ^ 3 + 3 * ε * z 0 ^ 2 / Real.sqrt (z 0 ^ 2 + ε ^ 2 / 2) ^ 5) (z 0) := by
    have := hR (z 0)
    convert ((hasDerivAt_id' (z 0)).const_mul ε).neg.div ((d_root hε (z 0)).pow 3) (pow_ne_zero 3 this) using 1
    simp only [Pi.pow_apply, Pi.neg_apply]; field_simp; ring
  have h2 := hR2 (z 0)
  have h0 := hR (z 0)
  have h1 := hk (z 0)
  have hw := (root_pos hε (z 0)).ne'
  have e6 : (-(ε * z 0) / Real.sqrt (z 0 ^ 2 + ε ^ 2 / 2) ^ 3) ^ 2 = ε ^ 2 * z 0 ^ 2 / (z 0 ^ 2 + ε ^ 2 / 2) ^ 3 := by
    rw [div_pow, ← pow_mul, show Real.sqrt (z 0 ^ 2 + ε ^ 2 / 2) ^ (3 * 2) = (Real.sqrt (z 0 ^ 2 + ε ^ 2 / 2) ^ 2) ^ 3 by ring, h2]
    ring
  constructor
  · refine hS.maxwell (Eventually.of_forall dP) dP1 ?_
    generalize Real.sqrt (z 0 ^ 2 + ε ^ 2 / 2) = w at *
    have hw2 : 2 * z 0 ^ 2 + ε ^ 2 = 2 * w ^ 2 := by linarith
    have hE : ε ^ 2 = 2 * w ^ 2 - 2 * z 0 ^ 2 := by linarith
    have hB : z 0 ^ 2 + ε ^ 2 / 2 = w ^ 2 := h2.symm
    simp only [hB, hw2]
    field_simp
    rw [hE]; ring
  · intro i k
    have h := hS.einstein (P := fun u => ε / Real.sqrt (u ^ 2 + ε ^ 2 / 2)) (κ := 1) (dP (z 0)) ?_ ?_ ?_ i k
    · exact h
    · rw [e6]; field_simp; ring
    · rw [e6]; field_simp; ring
    · rw [e6]; field_simp; ring

/-! ### A bridge for every mass -/

private lemma r_facts (m : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    0 < rCharge m ε ∧ 0 < 2 * rCharge m ε - 2 * m ∧ rCharge m ε * (2 * rCharge m ε - 2 * m) = rCharge m ε ^ 2 + ε ^ 2 / 2 := by
  have h0 : 0 < m ^ 2 + ε ^ 2 / 2 := by positivity
  have h1 := Real.sq_sqrt h0.le
  have h2 := Real.sqrt_pos.2 h0
  have h3 : |m| < Real.sqrt (m ^ 2 + ε ^ 2 / 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg m) (by linarith [show 0 < ε ^ 2 / 2 by positivity])
  have h4 := neg_abs_le m
  unfold rCharge
  exact ⟨by linarith, by linarith, by linear_combination h1⟩

theorem eqChargedBridge1935 : EqChargedBridge1935 := by
  intro ε hε
  refine ⟨fun x hx => ?_, fun x => ?_, fun m => ?_⟩
  · intro r
    have hw := root_pos hε (x 0)
    have h2 : r (x 0) ^ 2 = x 0 ^ 2 + ε ^ 2 / 2 := Real.sq_sqrt hw.le
    have hr : r (x 0) ≠ 0 := (Real.sqrt_pos.2 hw).ne'
    have hd : deriv r (x 0) = x 0 / r (x 0) := (d_root hε (x 0)).deriv
    have hk : 2 * x 0 ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hf : chargeFactor 0 (ε ^ 2) (r (x 0)) = 2 * x 0 ^ 2 / (2 * x 0 ^ 2 + ε ^ 2) := by
      unfold chargeFactor
      rw [h2]
      have := hw.ne'
      field_simp; ring
    refine ⟨by linarith, ?_, pot_radial _ _ _⟩
    rw [gCharge, pull_static, hd, hf, h2, gCharge0, gStatic]
    have e : (x 0 / r (x 0)) ^ 2 * (1 / (2 * x 0 ^ 2 / (2 * x 0 ^ 2 + ε ^ 2))) = 1 := by
      rw [div_pow, h2]; have := hw.ne'; field_simp
    rw [e]
  · refine bridge_nine contDiff_const (by fun_prop) ?_ ?_ (fun _ => one_ne_zero) (fun u => (root_pos hε u).ne') (fun u => ?_)
      (fun z hu hs => eqs_charge0 hε z hu hs) x
    · exact ContDiff.div (by fun_prop) (by fun_prop) fun u => by positivity
    · exact ContDiff.div contDiff_const (ContDiff.sqrt (by fun_prop) fun u => (root_pos hε u).ne') fun u =>
        (Real.sqrt_pos.2 (root_pos hε u)).ne'
    · have : 2 * u ^ 2 + ε ^ 2 ≠ 0 := by positivity
      simp [this]
  · obtain ⟨ha, hb, hab⟩ := r_facts m hε
    have hr : ∀ u : ℝ, rCharge m ε + u ^ 2 ≠ 0 := fun u => by positivity
    have hq : ∀ u : ℝ, 2 * rCharge m ε - 2 * m + u ^ 2 ≠ 0 := fun u => by positivity
    refine ⟨ha, fun x hx => ?_, fun x => ?_⟩
    · intro r
      have hd : deriv r (x 0) = 2 * x 0 := (d_shift (rCharge m ε) (x 0)).deriv
      have h1 := hr (x 0)
      have h2 := hq (x 0)
      have hf : chargeFactor m (ε ^ 2) (r (x 0)) = x 0 ^ 2 * (2 * rCharge m ε - 2 * m + x 0 ^ 2) / (rCharge m ε + x 0 ^ 2) ^ 2 := by
        change chargeFactor m (ε ^ 2) (rCharge m ε + x 0 ^ 2) = _
        unfold chargeFactor
        field_simp
        linear_combination 2 * hab
      refine ⟨?_, pot_radial _ _ _⟩
      rw [gCharge, pull_static, hd, hf, gChargeM, gStatic]
      have e : (2 * x 0) ^ 2 * (1 / (x 0 ^ 2 * (2 * rCharge m ε - 2 * m + x 0 ^ 2) / (rCharge m ε + x 0 ^ 2) ^ 2))
          = 4 * (rCharge m ε + x 0 ^ 2) ^ 2 / (2 * rCharge m ε - 2 * m + x 0 ^ 2) := by field_simp; ring
      rw [e]
    · refine bridge_nine ?_ (by fun_prop) ?_ ?_ (fun u => ?_) (fun u => pow_ne_zero 2 (hr u)) (fun u => ?_)
        (fun z hu hs => eqs_seam ha hb (by linarith) z hu hs) x
      · exact ContDiff.div (by fun_prop) (by fun_prop) hq
      · exact ContDiff.div (by fun_prop) (by fun_prop) fun u => pow_ne_zero 2 (hr u)
      · exact ContDiff.div contDiff_const (by fun_prop) hr
      · exact div_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 (hr u))) (hq u)
      · simp [hr u, hq u]

end Einstein1935.EinsteinRosen
