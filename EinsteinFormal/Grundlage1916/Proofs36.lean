import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs35
import EinsteinFormal.Grundlage1916.Statements36

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 20, leg 36

The eleven Props of `Statements36.lean`.

* Algebra at a point: (65a) componentwise, with Mathlib's vector product (`eq65a`); F^{μν} = ε_μ ε_ν F_{μν},
  ε = (−1, −1, −1, 1), where g = (4) at the point (`up62_flat`), and the Maxwell-Poynting expressions through it
  (`eqPoynting815`).
* (60a), (60b), (63a): the rows of (60a) as the last member of (37) (`row60a_eq`); the swaps of (37) through leg 27's
  `pd_anti` where F is antisymmetric on U (`B37_swaps`), so (60) at all 64 triples from the four rows (`eq60a`); the
  rows of (60a) through 𝔥, 𝔢 of (61) (`eq60b`); the four components of ∂G^{μν}/∂x_ν through 𝔥′, 𝔢′ of (64), and
  𝔥′ = 𝔥, 𝔢′ = 𝔢 where g = (4) at the point, through `up62_flat` (`eq63a`).
* (59), (60): F of (59) antisymmetric (`rot36_anti36`); (60) through the symmetry of second derivatives (the 1915
  layer's `pd2_comm`; `B37_rot36`); the antisymmetry of the left side of (60) through leg 27's `eq37Antisym` on the
  whole space; `phiC`, whose only nonzero components are F_{31} = x₁ = −F_{13} (`pd_halfsq`, `rot36_phiC`, `eq60`).
* (62), (63): F^{μν} antisymmetric where F_{αβ} is, for every g (`up62_anti36`); F^{μν} differentiable at the point
  where g and F are and det g ≠ 0 (leg 27's `diff_gup`; `diff_up62`); det g = −1 where √−g = 1
  (`det_eq_of_sqrtg36`); the second clause through leg 27's `eq40` with √−g = 1 near the point (`eq63`); for `gE`
  with `F14`, √−g = e^{x₄/2} (`sqrtg_gE36`), F^{14} = −e^{−x₄} = −F^{41} and no other component (leg 30's `pd_expk`;
  `pd_expneg36`, `up62_gE_F14`, `F14_anti`), ∂(√−g F^{1β})/∂x_β term by term (`pd_gE_F14_sq`), and `eq40` on the whole
  space for the divergence of (40).
* Maxwell's equations in the field (4): rot, ∂/∂t and div agree for fields that agree near the point
  (`rot3_congr36`, `dt3_congr36`, `div3_congr36`); `eqMaxwell813` from `eq60a`, `eq60b` and `eq63a`, with 𝔥′ = 𝔥 and
  𝔢′ = 𝔢 near the point.
* The rows of pp. 814–815: sums reordered (`sum6_reorder36`, `sum4_dcab36`, with leg 27's `sum_swap_pairs`,
  `sum_rot3`) and ∂ through four sums (`pd_sum4_36`); the ϰ row by the product rule (`dFU36`, `row1_36`); the (60) step
  from (60) at the point and the antisymmetry of F near it (`row2_36`); the unfolding of F^{μν} (`row3_36`); the
  bracket by renaming, g^{μν} symmetric where g is symmetric at the point (leg 27's `gup_symm`; `row4_36`); the split
  by the product rule (`pd_ggff36`, `row5_36`); the short row (`row6_36`); the row of p. 815 with ∂g_{ϱτ}, through
  ∂g^{μν}/∂x_σ = −g^{μϱ} g^{ντ} ∂g_{ϱτ}/∂x_σ (leg 27's `dgup_symm`; `X66_row815`); the contrast at the origin for
  `dField` with `F1424` (leg 27's `pd_dField`, `gup_dField0`; `row815_contrast36`); `eq66Rows`.
* (66), (66a): F_{αβ} F^{αβ} differentiable (`diff_ff36`); ϰ_σ = ∂T_σ^ν/∂x_ν − (the second term of the split row)
  in any coordinates (`kap_divT36`); the second term of (66) as −`row815` − ⅛ F_{αβ} F^{αβ} g^{μν} ∂g_{μν}/∂x_σ
  (`t66_eq36`); g^{μν} ∂g_{μν}/∂x_σ = 0 where √−g = 1 on an open set (leg 27's `sqrtg_log_deriv`; `sumgd_zero36`);
  the relation in any coordinates (`kap_rhs66_36`); `eq66`, with F_{αβ} F^{αβ} = −2e^{−x₄} and
  g^{μν} ∂g_{μν}/∂x₄ = 1 for `gE` with `F14` (leg 33's `gup_gE`, `pd_gE`).
* The equivalence with (57), (57a): ∂g^{μν}/∂x_σ T_{μν} = −g^{μϱ} ∂g_{ϱτ}/∂x_σ T_μ^τ for every array T (leg 27's
  `g_gup`, `dgup_symm`, `sum_move4`, `sum_rot3`; `dgT_eq36`), so the second term of (66) is ½ ∂g^{μν}/∂x_σ T_{μν}
  (`t66_half_dgT36`); T^{αβ} of (66a) symmetric where g is symmetric at the point (`Tup_symm36`); the third clause
  through `eq66` and the second clause of leg 34's `eq57a` (`eq66Equiv`).
* Further lemmas: the antisymmetry of F at the point alone does not give (60) from the four rows of (60a) (F_{11} = x₁,
  `eq60a_needs_local_antisym`); the summed reading of the printed (60) fails for `phiC` (`printed60_sum_false`); the
  symmetry of g cannot be dropped from the "aus Symmetriegründen" row (leg 32's `Gup1` with `FQr`,
  `eq66Rows_needs_symm`); every ∂g_{στ}/∂x_σ of `dField2` is 0 at the origin while the second term of the split row is
  ½, so no assignment of free and summed indices repairs the printed row of p. 815 (`row815P_unrepairable`); √−g a
  positive constant on an open set, of any value, suffices for (63) and (66) (`eq63_eq66_const_volume`); the hypotheses
  of the third clause of `Eq66Equiv` are met by leg 33's `gR` with `F34r`, with ϰ_σ = 0, (57a) and T_4^4 = ½
  (`eq66Equiv_witness_gR`).
-/

open Einstein1915.Nov4 (Pt pd pd2 br pd_eq_of_eventuallyEq pd_add pd_sub pd_neg pd_sum pd_const pd_const_mul pd_mul
  pd2_comm differentiableAt_pd)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

/-! ## Algebra at a point: (65a), the Maxwell-Poynting expressions -/

theorem eq65a : Eq65a := by
  intro F J y hF
  have d : ∀ μ, F y μ μ = 0 := fun μ => by linarith [hF μ μ]
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;>
      simp [kap65, e61, h61, i65, cross_apply, Fin.sum_univ_four, d, hF 1 0, hF 2 0, hF 2 1] <;> ring
  · simp [kap65, e61, i65, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, d, hF 3 0, hF 3 1, hF 3 2]
    ring

/-- F^{μν} at y where g = (4) at y: F^{μν} = ε_μ ε_ν F_{μν}, ε = (−1, −1, −1, 1). -/
theorem up62_flat {g F : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hg : g y = Matrix.diagonal ![-1, -1, -1, 1])
    (μ ν : Fin 4) :
    up62 g F y μ ν = (![-1, -1, -1, 1] : Fin 4 → ℝ) μ * (![-1, -1, -1, 1] : Fin 4 → ℝ) ν * F y μ ν := by
  have hinv : gup (g y) = Matrix.diagonal ![-1, -1, -1, 1] := by
    have h : Matrix.diagonal (![-1, -1, -1, 1] : Fin 4 → ℝ) * Matrix.diagonal ![-1, -1, -1, 1] = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; arith_congr; ext i; fin_cases i <;> norm_num
    rw [gup_eq, hg, inv_eq_right_inv h, diagonal_transpose]
  simp only [up62, up2, Matrix.of_apply, hinv, diagonal_apply]
  simp [Finset.sum_ite_eq]

theorem eqPoynting815 : EqPoynting815 := by
  intro g F y hg hF
  have u := up62_flat (F := F) hg
  have d : ∀ μ, F y μ μ = 0 := fun μ => by linarith [hF μ μ]
  refine ⟨?_, fun k => ?_, fun k => ?_, fun j k => ?_⟩
  · simp only [T66, ff, u, delta, Matrix.of_apply, Fin.sum_univ_four, e61, h61, dotProduct, Fin.sum_univ_three]
    simp [d, hF 1 0, hF 2 0, hF 2 1, hF 3 0, hF 3 1, hF 3 2]
    ring
  · fin_cases k <;>
      simp [T66, ff, u, delta, Fin.sum_univ_four, e61, h61, cross_apply, d, hF 1 0, hF 2 0, hF 2 1, hF 3 0,
        hF 3 1, hF 3 2] <;> ring
  · fin_cases k <;>
      simp [T66, ff, u, delta, Fin.sum_univ_four, e61, h61, cross_apply, d, hF 1 0, hF 2 0, hF 2 1, hF 3 0,
        hF 3 1, hF 3 2] <;> ring
  · fin_cases j <;> fin_cases k <;>
      simp [T66, ff, u, delta, Fin.sum_univ_four, e61, h61, dotProduct, Fin.sum_univ_three, d, hF 1 0, hF 2 0,
        hF 2 1, hF 3 0, hF 3 1, hF 3 2] <;> ring

/-! ## (60a), (60b), (63a): the rows written out -/

theorem row60a_eq (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) :
    row60a F y = ![B37 F y 1 2 3, B37 F y 2 3 0, B37 F y 3 0 1, B37 F y 0 1 2] := by
  funext k; fin_cases k <;> rfl

/-- The relations of leg 27's `eq37Antisym`, at x, where F is antisymmetric on U. -/
theorem B37_swaps {F : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {x : Pt} (hU : IsOpen U) (hx : x ∈ U)
    (hF : ∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) (μ ν σ : Fin 4) :
    B37 F x ν μ σ = -B37 F x μ ν σ ∧ B37 F x μ σ ν = -B37 F x μ ν σ ∧ B37 F x σ ν μ = -B37 F x μ ν σ := by
  have p := pd_anti hU hx hF
  refine ⟨?_, ?_, ?_⟩ <;> simp only [B37]
  · rw [p ν μ σ, p μ σ ν, p σ ν μ]; ring
  · rw [p μ σ ν, p σ ν μ, p ν μ σ]; ring
  · rw [p σ ν μ, p ν μ σ, p μ σ ν]; ring

theorem eq60a : Eq60a := by
  refine ⟨row60a_eq, fun F U x hU hx hF => ⟨fun h k => ?_, fun h ρ σ τ => ?_⟩⟩
  · rw [row60a_eq]; fin_cases k <;> simp [h]
  · have h0 : B37 F x 1 2 3 = 0 := by simpa [row60a_eq] using h 0
    have h1 : B37 F x 2 3 0 = 0 := by simpa [row60a_eq] using h 1
    have h2 : B37 F x 3 0 1 = 0 := by simpa [row60a_eq] using h 2
    have h3 : B37 F x 0 1 2 = 0 := by simpa [row60a_eq] using h 3
    have a1 := B37_swaps hU hx hF ρ σ τ
    have a2 := B37_swaps hU hx hF τ σ ρ
    clear h
    fin_cases ρ <;> fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
      linarith [a1.1, a1.2.1, a1.2.2, a2.1, a2.2.1, a2.2.2]

theorem eq60b : Eq60b := by
  intro F U x hU hx hF
  have p := pd_anti hU hx hF
  have r0 : row60a F x 0 = dt3 (h61 F) x 0 + rot3 (e61 F) x 0 := by
    simp [row60a, dt3, rot3, h61, e61]; linarith [p 3 1 2]
  have r1 : row60a F x 1 = -(dt3 (h61 F) x 1 + rot3 (e61 F) x 1) := by
    simp [row60a, dt3, rot3, h61, e61]; linarith [p 3 0 2, p 0 2 3]
  have r2 : row60a F x 2 = dt3 (h61 F) x 2 + rot3 (e61 F) x 2 := by
    simp [row60a, dt3, rot3, h61, e61]; linarith [p 3 0 1]
  have r3 : row60a F x 3 = div3 (h61 F) x := by
    simp [row60a, div3, h61]; ring
  refine ⟨r0, r1, r2, r3, ⟨fun h => ⟨fun k => ?_, ?_⟩, fun h k => ?_⟩⟩
  · fin_cases k
    · simpa [r0] using h 0
    · have := h 1; rw [r1] at this; show dt3 (h61 F) x 1 + rot3 (e61 F) x 1 = 0; linarith
    · simpa [r2] using h 2
  · simpa [r3] using h 3
  · obtain ⟨h1, h2⟩ := h
    fin_cases k
    · simpa [r0] using h1 0
    · simp [r1, h1 1]
    · simpa [r2] using h1 2
    · simpa [r3] using h2

theorem eq63a : Eq63a := by
  refine ⟨fun G J U x hU hx hG => ?_, fun g F y hg hF => ?_⟩
  · have p := pd_anti hU hx hG
    have d : ∀ μ c, pd (fun z => G z μ μ) c x = 0 := fun μ c => by linarith [p μ μ c]
    have q0 : div63 G x 0 = rot3 (h64 G) x 0 - dt3 (e64 G) x 0 := by
      simp [div63, rot3, dt3, h64, e64, Fin.sum_univ_four, pd_neg]; linarith [d 0 0, p 0 2 2]
    have q1 : div63 G x 1 = rot3 (h64 G) x 1 - dt3 (e64 G) x 1 := by
      simp [div63, rot3, dt3, h64, e64, Fin.sum_univ_four, pd_neg]; linarith [d 1 1, p 1 0 0]
    have q2 : div63 G x 2 = rot3 (h64 G) x 2 - dt3 (e64 G) x 2 := by
      simp [div63, rot3, dt3, h64, e64, Fin.sum_univ_four, pd_neg]; linarith [d 2 2, p 2 1 1]
    have q3 : div63 G x 3 = div3 (e64 G) x := by
      simp [div63, div3, e64, Fin.sum_univ_four, pd_neg]; linarith [d 3 3, p 3 0 0, p 3 1 1, p 3 2 2]
    refine ⟨q0, q1, q2, q3, ⟨fun h => ⟨fun k => ?_, ?_⟩, fun h μ => ?_⟩⟩
    · fin_cases k
      · simp [i65, ← q0, h 0]
      · simp [i65, ← q1, h 1]
      · simp [i65, ← q2, h 2]
    · rw [← q3, h 3]
    · obtain ⟨h1, h2⟩ := h
      fin_cases μ
      · simpa [i65, q0] using h1 0
      · simpa [i65, q1] using h1 1
      · simpa [i65, q2] using h1 2
      · simpa [q3] using h2
  · have u := up62_flat (F := F) hg
    refine ⟨funext fun k => ?_, funext fun k => ?_⟩ <;> fin_cases k <;> simp [h64, h61, e64, e61, u]

/-! ## (59), (60): the potential -/

theorem rot36_anti36 (φ : Pt → Fin 4 → ℝ) (y : Pt) (μ ν : Fin 4) : rot36 φ y μ ν = -rot36 φ y ν μ := by
  simp only [rot36, Matrix.of_apply]; ring

theorem B37_rot36 {φ : Pt → Fin 4 → ℝ} {x : Pt} (hφ : ∀ ν, ContDiffAt ℝ 2 (fun z => φ z ν) x) (ρ σ τ : Fin 4) :
    B37 (rot36 φ) x ρ σ τ = 0 := by
  have e : ∀ a b c, pd (fun z => rot36 φ z a b) c x
      = pd2 (fun z => φ z a) b c x - pd2 (fun z => φ z b) a c x := fun a b c => by
    simp only [rot36, Matrix.of_apply]
    exact pd_sub (differentiableAt_pd (hφ a) b) (differentiableAt_pd (hφ b) a) c
  simp only [B37, e]
  rw [pd2_comm (hφ ρ) σ τ, pd2_comm (hφ σ) ρ τ, pd2_comm (hφ τ) σ ρ]; ring

theorem pd_halfsq (c : Fin 4) (z : Pt) : pd (fun w : Pt => w 0 ^ 2 / 2) c z = if c = 0 then z 0 else 0 := by
  have d0 : DifferentiableAt ℝ (fun w : Pt => w 0) z := differentiableAt_apply 0 z
  have hm := pd_mul (x := z) d0 d0 c
  have hc := pd_const_mul (x := z) (f := fun w : Pt => w 0 * w 0) (by fun_prop) (1 / 2) c
  have e : (fun w : Pt => w 0 ^ 2 / 2) = fun w => (1 / 2 : ℝ) * (w 0 * w 0) := funext fun w => by ring
  rw [e, hc, hm, pd_coord']
  by_cases h : c = 0
  · subst h; simp only [ite_true]; ring
  · simp only [h, Ne.symm h, ite_false]; ring

theorem rot36_phiC (z : Pt) (μ ν : Fin 4) :
    rot36 phiC z μ ν = (if μ = 2 ∧ ν = 0 then z 0 else 0) - (if ν = 2 ∧ μ = 0 then z 0 else 0) := by
  have e : ∀ a c, pd (fun w => phiC w a) c z = if a = 2 ∧ c = 0 then z 0 else 0 := fun a c => by
    by_cases ha : a = 2
    · subst ha
      have e2 : (fun w => phiC w 2) = fun w : Pt => w 0 ^ 2 / 2 := funext fun w => by simp [phiC]
      rw [e2, pd_halfsq]; by_cases hc : c = 0 <;> simp [hc]
    · have e0 : (fun w => phiC w a) = fun _ : Pt => (0 : ℝ) := funext fun w => by simp [phiC, ha]
      rw [e0, pd_const']; simp [ha]
  simp only [rot36, Matrix.of_apply, e]

theorem eq60 : Eq60 := by
  refine ⟨rot36_anti36, fun φ x hφ => B37_rot36 hφ, fun φ y => ?_, fun y => ?_⟩
  · exact eq37Antisym (rot36 φ) Set.univ y isOpen_univ (Set.mem_univ y) fun z _ => rot36_anti36 φ z
  · have f01 : (fun z => rot36 phiC z 0 1) = fun _ => (0 : ℝ) := funext fun z => by simp [rot36_phiC]
    have f12 : (fun z => rot36 phiC z 1 2) = fun _ => (0 : ℝ) := funext fun z => by simp [rot36_phiC]
    have f20 : (fun z => rot36 phiC z 2 0) = fun z : Pt => z 0 := funext fun z => by simp [rot36_phiC]
    simp only [P60, B37, f01, f12, f20, pd_const', pd_coord']
    norm_num

/-! ## (62), (63): F^{μν} and the divergence of (40) -/

theorem up62_anti36 {g F : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hF : ∀ α β, F y α β = -F y β α)
    (μ ν : Fin 4) : up62 g F y μ ν = -up62 g F y ν μ := by
  simp only [up62, up2, Matrix.of_apply]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hF a b]; ring

theorem diff_up62 {g F : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt}
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0)
    (hF : ∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun z => up62 g F z μ ν) x := by
  simp only [up62, up2, Matrix.of_apply]
  exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
    ((diff_gup hg hd μ α).mul (diff_gup hg hd ν β)).mul (hF α β)

theorem det_eq_of_sqrtg36 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (h : sqrtg g x = 1) : (g x).det = -1 := by
  have h' := h; simp only [sqrtg] at h'
  have := (Real.sqrt_eq_one).1 h'
  linarith

theorem sqrtg_gE36 (z : Pt) : sqrtg gE z = Real.exp ((1 / 2) * z 3) := by
  rw [sqrtg, gE_det, neg_neg, Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]
  ring_nf

theorem pd_expneg36 (c : Fin 4) (w : Pt) :
    pd (fun z : Pt => Real.exp (-z 3)) c w = if c = 3 then -Real.exp (-w 3) else 0 := by
  have h := pd_expk (-1) c w
  simp only [neg_one_mul] at h
  exact h

theorem up62_gE_F14 (z : Pt) (μ ν : Fin 4) : up62 gE F14 z μ ν =
    if μ = 0 ∧ ν = 3 then -Real.exp (-z 3) else if μ = 3 ∧ ν = 0 then Real.exp (-z 3) else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [up62, up2, gup_gE, F14]

theorem F14_anti (y : Pt) (a b : Fin 4) : F14 y a b = -F14 y b a := by
  fin_cases a <;> fin_cases b <;> simp [F14]

/-- The sum of (40) for gE and F14, term by term: √−g F^{1β} = −e^{−x₄/2} at β = 4, 0 otherwise. -/
theorem pd_gE_F14_sq (β : Fin 4) (y : Pt) : pd (fun z => sqrtg gE z * up62 gE F14 z 0 β) β y
    = if β = 3 then 1 / 2 * Real.exp (-1 / 2 * y 3) else 0 := by
  have f : (fun z => sqrtg gE z * up62 gE F14 z 0 β)
      = fun z => if β = 3 then -Real.exp (-1 / 2 * z 3) else 0 := funext fun z => by
    rw [up62_gE_F14, sqrtg_gE36]
    by_cases h : β = 3
    · subst h
      simp only [and_self, ite_true]
      rw [mul_neg, ← Real.exp_add]; ring_nf
    · simp [h]
  rw [f]
  by_cases h : β = 3
  · subst h
    simp only [ite_true, pd_neg, pd_expk]
    ring
  · simp [h, pd_const']

theorem eq63 : Eq63 := by
  refine ⟨fun g F y hF => up62_anti36 hF, fun g F U x hU hx hs hsq hg hF hFa μ => ?_, fun y => ⟨?_, ?_⟩⟩
  · have hdet : (g x).det = -1 := det_eq_of_sqrtg36 (hsq x hx)
    have hd : (g x).det ≠ 0 := by rw [hdet]; norm_num
    have h40 := (eq40 g U x (up62 g F) hU hx hs hg (by rw [hdet]; norm_num) (diff_up62 hg hd hF)
      (up62_anti36 hFa) μ).2
    rw [h40, hsq x hx, inv_one, one_mul]
    refine Finset.sum_congr rfl fun β _ => pd_eq_of_eventuallyEq ?_ β
    exact Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => by simp only [hsq z hz, one_mul]
  · have e : ∀ ν, (fun z => up62 gE F14 z 0 ν) = fun z => if ν = 3 then -Real.exp (-z 3) else 0 :=
      fun ν => funext fun z => by rw [up62_gE_F14]; by_cases h : ν = 3 <;> simp [h]
    simp only [div63, e, Fin.sum_univ_four]
    simp [pd_const', pd_neg, pd_expneg36]
  · have hA : ∀ α β, DifferentiableAt ℝ (fun z => up62 gE F14 z α β) y :=
      diff_up62 (fun μ ν => (gE_smooth μ ν).differentiable (by simp) y)
        (by rw [gE_det]; exact neg_ne_zero.2 (Real.exp_pos _).ne')
        (fun α β => by simp only [F14]; exact differentiableAt_const _)
    have h40 := (eq40 gE Set.univ y (up62 gE F14) isOpen_univ (Set.mem_univ y) (fun z _ => gE_symm z)
      (fun μ ν => (gE_smooth μ ν).differentiable (by simp) y) (by rw [gE_det]; linarith [Real.exp_pos (y 3)])
      hA (up62_anti36 (F14_anti y)) 0).2
    have hx : (Real.exp (1 / 2 * y 3))⁻¹ = Real.exp (-1 / 2 * y 3) := by rw [← Real.exp_neg]; ring_nf
    have hy : Real.exp (-y 3) = Real.exp (-1 / 2 * y 3) * Real.exp (-1 / 2 * y 3) := by
      rw [← Real.exp_add]; ring_nf
    rw [h40, Fin.sum_univ_four, pd_gE_F14_sq, pd_gE_F14_sq, pd_gE_F14_sq, pd_gE_F14_sq, sqrtg_gE36, hx, hy]
    simp
    ring

/-! ## pp. 813-814: Maxwell's equations in the field (4) -/

theorem rot3_congr36 {A B : Pt → Fin 3 → ℝ} {x : Pt} (h : ∀ᶠ z in 𝓝 x, A z = B z) : rot3 A x = rot3 B x := by
  have hk : ∀ k, (fun z => A z k) =ᶠ[𝓝 x] fun z => B z k := fun k => h.mono fun z hz => congrFun hz k
  simp only [rot3, pd_eq_of_eventuallyEq (hk 0), pd_eq_of_eventuallyEq (hk 1), pd_eq_of_eventuallyEq (hk 2)]

theorem dt3_congr36 {A B : Pt → Fin 3 → ℝ} {x : Pt} (h : ∀ᶠ z in 𝓝 x, A z = B z) : dt3 A x = dt3 B x := by
  have hk : ∀ k, (fun z => A z k) =ᶠ[𝓝 x] fun z => B z k := fun k => h.mono fun z hz => congrFun hz k
  funext k; simp only [dt3, pd_eq_of_eventuallyEq (hk k)]

theorem div3_congr36 {A B : Pt → Fin 3 → ℝ} {x : Pt} (h : ∀ᶠ z in 𝓝 x, A z = B z) : div3 A x = div3 B x := by
  have hk : ∀ k, (fun z => A z k) =ᶠ[𝓝 x] fun z => B z k := fun k => h.mono fun z hz => congrFun hz k
  simp only [div3, pd_eq_of_eventuallyEq (hk 0), pd_eq_of_eventuallyEq (hk 1), pd_eq_of_eventuallyEq (hk 2)]

theorem eqMaxwell813 : EqMaxwell813 := by
  intro F J U x hU hx hF
  set G := up62 flatMetric F with hGdef
  have hG : ∀ z ∈ U, ∀ μ ν, G z μ ν = -G z ν μ := fun z hz => up62_anti36 (hF z hz)
  have hh : ∀ᶠ z in 𝓝 x, h64 G z = h61 F z :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => (eq63a.2 flatMetric F z rfl (hF z hz)).1
  have he : ∀ᶠ z in 𝓝 x, e64 G z = e61 F z :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => (eq63a.2 flatMetric F z rfl (hF z hz)).2
  have m60 := (eq60a.2 F U x hU hx hF).trans (eq60b F U x hU hx hF).2.2.2.2
  have m63 := (eq63a.1 G J U x hU hx hG).2.2.2.2
  rw [rot3_congr36 hh, dt3_congr36 he, div3_congr36 he] at m63
  rw [m60, m63]
  tauto

/-! ## pp. 814-815: the rows from ϰ_σ to (66) -/

/-- Six nested sums reordered (μ, τ, ν, ρ, α, β) ↦ (α, β, μ, ν, ρ, τ). -/
theorem sum6_reorder36 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ μ, ∑ τ, ∑ ν, ∑ ρ, ∑ α, ∑ β, f α β μ ν ρ τ = ∑ α, ∑ β, ∑ μ, ∑ ν, ∑ ρ, ∑ τ, f α β μ ν ρ τ := by
  calc ∑ μ, ∑ τ, ∑ ν, ∑ ρ, ∑ α, ∑ β, f α β μ ν ρ τ
      = ∑ μ, ∑ τ, ∑ α, ∑ β, ∑ ν, ∑ ρ, f α β μ ν ρ τ :=
        sum_congr rfl fun μ _ => sum_congr rfl fun τ _ => sum_swap_pairs fun ν ρ α β => f α β μ ν ρ τ
    _ = ∑ α, ∑ β, ∑ μ, ∑ τ, ∑ ν, ∑ ρ, f α β μ ν ρ τ :=
        sum_swap_pairs fun μ τ α β => ∑ ν, ∑ ρ, f α β μ ν ρ τ
    _ = ∑ α, ∑ β, ∑ μ, ∑ ν, ∑ ρ, ∑ τ, f α β μ ν ρ τ :=
        sum_congr rfl fun α _ => sum_congr rfl fun β _ => sum_congr rfl fun μ _ =>
          sum_rot3 fun τ ν ρ => f α β μ ν ρ τ

/-- Four nested sums reordered (a, b, c, d) ↦ (d, c, a, b). -/
theorem sum4_dcab36 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d :=
  (sum_swap_pairs f).trans sum_comm

theorem pd_sum4_36 {x : Pt} {f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Pt → ℝ}
    (hf : ∀ a b c d, DifferentiableAt ℝ (f a b c d) x) (s : Fin 4) :
    pd (fun z => ∑ a, ∑ b, ∑ c, ∑ d, f a b c d z) s x = ∑ a, ∑ b, ∑ c, ∑ d, pd (f a b c d) s x := by
  have h3 : ∀ a b c, DifferentiableAt ℝ (fun z => ∑ d, f a b c d z) x := fun a b c =>
    DifferentiableAt.fun_sum fun d _ => hf a b c d
  have h2 : ∀ a b, DifferentiableAt ℝ (fun z => ∑ c, ∑ d, f a b c d z) x := fun a b =>
    DifferentiableAt.fun_sum fun c _ => h3 a b c
  have h1 : ∀ a, DifferentiableAt ℝ (fun z => ∑ b, ∑ c, ∑ d, f a b c d z) x := fun a =>
    DifferentiableAt.fun_sum fun b _ => h2 a b
  rw [pd_sum h1]
  refine sum_congr rfl fun a _ => ?_
  rw [pd_sum (h2 a)]
  refine sum_congr rfl fun b _ => ?_
  rw [pd_sum (h3 a b)]
  exact sum_congr rfl fun c _ => pd_sum (hf a b c) s

section Rows

variable {g F : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {x : Pt}

theorem dFU36 (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0)
    (hF : ∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) (σ μ ν : Fin 4) :
    DifferentiableAt ℝ (fun z => F z σ μ * up62 g F z μ ν) x :=
  (hF σ μ).mul (diff_up62 hg hd hF μ ν)

/-- The ϰ row: ϰ_σ = ∂(F_{σμ} F^{μν})/∂x_ν − F^{μν} ∂F_{σμ}/∂x_ν. -/
theorem row1_36 (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0)
    (hF : ∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) (σ : Fin 4) :
    kap65 F (div63 (up62 g F)) x σ
      = ∑ ν, pd (fun z => ∑ μ, F z σ μ * up62 g F z μ ν) ν x
        - ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z σ μ) ν x := by
  have e : ∀ ν, pd (fun z => ∑ μ, F z σ μ * up62 g F z μ ν) ν x
      = ∑ μ, (F x σ μ * pd (fun z => up62 g F z μ ν) ν x + up62 g F x μ ν * pd (fun z => F z σ μ) ν x) :=
    fun ν => by
      rw [pd_sum fun μ => dFU36 hg hd hF σ μ ν]
      exact sum_congr rfl fun μ _ => pd_mul (hF σ μ) (diff_up62 hg hd hF μ ν) ν
  simp only [e]
  simp only [sum_add_distrib, kap65, div63, Fin.sum_univ_four]
  ring

/-- The (60) step: F^{μν} ∂F_{σμ}/∂x_ν = −½ F^{μν} ∂F_{μν}/∂x_σ. -/
theorem row2_36 (hU : IsOpen U) (hx : x ∈ U) (hFa : ∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ)
    (h60 : ∀ ρ σ τ, B37 F x ρ σ τ = 0) (σ : Fin 4) :
    ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z σ μ) ν x
      = -(1 / 2) * ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z μ ν) σ x := by
  have hFu := up62_anti36 (g := g) (hFa x hx)
  have hdA : ∀ a b c, pd (fun z => F z a b) c x = -pd (fun z => F z b a) c x := pd_anti hU hx hFa
  have hS : ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z σ μ) ν x
      = ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z ν σ) μ x := by
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hFu b a, hdA σ b a]; ring
  have h2 : ∀ μ ν, up62 g F x μ ν * pd (fun z => F z σ μ) ν x + up62 g F x μ ν * pd (fun z => F z ν σ) μ x
      = -(up62 g F x μ ν * pd (fun z => F z μ ν) σ x) := fun μ ν => by
    have h := h60 σ μ ν
    simp only [B37] at h
    linear_combination up62 g F x μ ν * h
  have hsum : ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z σ μ) ν x
      + ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z ν σ) μ x
      = -∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z μ ν) σ x := by
    rw [← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun μ _ => ?_
    rw [← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun ν _ => h2 μ ν
  linarith

/-- The unfolding: F^{μν} = g^{μα} g^{νβ} F_{αβ}. -/
theorem row3_36 (σ : Fin 4) :
    -(1 / 2) * ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z μ ν) σ x
      = -(1 / 2) * ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x := by
  simp only [up62, up2, Matrix.of_apply, sum_mul]

/-- The bracket: the two halves agree after renaming, g symmetric at x. -/
theorem row4_36 (hs : ∀ μ ν, g x μ ν = g x ν μ) (σ : Fin 4) :
    -(1 / 2) * ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x
      = -(1 / 4) * (∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x
        + ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * pd (fun z => F z α β) σ x * F x μ ν) := by
  have h : ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * pd (fun z => F z α β) σ x * F x μ ν
      = ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x := by
    conv_lhs => rw [sum_swap_pairs]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [gup_symm (g x) hs c a, gup_symm (g x) hs d b]; ring
  rw [h]; ring

theorem pd_ggff36 (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0)
    (hF : ∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) (μ ν α β σ : Fin 4) :
    pd (fun z => gup (g z) μ α * gup (g z) ν β * F z α β * F z μ ν) σ x
      = gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x
        + F x μ ν * (gup (g x) μ α * gup (g x) ν β * pd (fun z => F z α β) σ x
          + F x α β * pd (fun z => gup (g z) μ α * gup (g z) ν β) σ x) := by
  have h1 : DifferentiableAt ℝ (fun z => gup (g z) μ α * gup (g z) ν β) x :=
    (diff_gup hg hd μ α).mul (diff_gup hg hd ν β)
  have h2 : DifferentiableAt ℝ (fun z => gup (g z) μ α * gup (g z) ν β * F z α β) x := h1.mul (hF α β)
  rw [pd_mul h2 (hF μ ν), pd_mul h1 (hF α β)]

/-- The split: the product rule on F_{αβ} F_{μν} g^{μα} g^{νβ}. -/
theorem row5_36 (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0)
    (hF : ∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) (σ : Fin 4) :
    -(1 / 4) * (∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x
        + ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * pd (fun z => F z α β) σ x * F x μ ν)
      = -(1 / 4) * pd (fun z => ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g z) μ α * gup (g z) ν β * F z α β * F z μ ν) σ x
        + X66 g F σ x := by
  have hdiff : ∀ μ ν α β, DifferentiableAt ℝ (fun z => gup (g z) μ α * gup (g z) ν β * F z α β * F z μ ν) x :=
    fun μ ν α β => (((diff_gup hg hd μ α).mul (diff_gup hg hd ν β)).mul (hF α β)).mul (hF μ ν)
  have hX : X66 g F σ x = 1 / 4 * ∑ μ, ∑ ν, ∑ α, ∑ β,
      F x α β * F x μ ν * pd (fun z => gup (g z) μ α * gup (g z) ν β) σ x := by
    rw [X66, sum_swap_pairs]
  have hb : ∑ μ, ∑ ν, ∑ α, ∑ β, F x μ ν * (gup (g x) μ α * gup (g x) ν β * pd (fun z => F z α β) σ x)
      = ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * pd (fun z => F z α β) σ x * F x μ ν :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hc : ∑ μ, ∑ ν, ∑ α, ∑ β, F x μ ν * (F x α β * pd (fun z => gup (g z) μ α * gup (g z) ν β) σ x)
      = ∑ μ, ∑ ν, ∑ α, ∑ β, F x α β * F x μ ν * pd (fun z => gup (g z) μ α * gup (g z) ν β) σ x :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [pd_sum4_36 hdiff]
  simp only [pd_ggff36 hg hd hF, mul_add, sum_add_distrib]
  rw [hb, hc, hX]; ring

/-- The short row: F_{αβ} F_{μν} g^{μα} g^{νβ} = F^{μν} F_{μν}. -/
theorem row6_36 (σ : Fin 4) :
    -(1 / 4) * pd (fun z => ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g z) μ α * gup (g z) ν β * F z α β * F z μ ν) σ x
      = -(1 / 4) * pd (fun z => ∑ μ, ∑ ν, up62 g F z μ ν * F z μ ν) σ x := by
  have e : (fun z : Pt => ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g z) μ α * gup (g z) ν β * F z α β * F z μ ν)
      = fun z => ∑ μ, ∑ ν, up62 g F z μ ν * F z μ ν :=
    funext fun z => by simp only [up62, up2, Matrix.of_apply, sum_mul]
  rw [e]

/-- The row of p. 815: ¼ F_{αβ} F_{μν} ∂(g^{μα} g^{νβ})/∂x_σ = −½ F^{μτ} F_{μν} g^{νϱ} ∂g_{ϱτ}/∂x_σ. -/
theorem X66_row815 (hU : IsOpen U) (hx : x ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0)
    (hFx : ∀ α β, F x α β = -F x β α) (σ : Fin 4) : X66 g F σ x = row815 g F σ x := by
  have hGs : ∀ a b, gup (g x) a b = gup (g x) b a := gup_symm (g x) (hs x hx)
  have hP : ∀ a b, pd (fun z => gup (g z) a b) σ x
      = -∑ ρ, ∑ τ, gup (g x) a ρ * gup (g x) b τ * pd (fun z => g z ρ τ) σ x :=
    fun a b => dgup_symm hU hx hs hg hd (Pi.single σ 1) a b
  have hm : ∀ μ ν α β, pd (fun z => gup (g z) μ α * gup (g z) ν β) σ x
      = gup (g x) μ α * pd (fun z => gup (g z) ν β) σ x + gup (g x) ν β * pd (fun z => gup (g z) μ α) σ x :=
    fun μ ν α β => pd_mul (diff_gup hg hd μ α) (diff_gup hg hd ν β) σ
  have hX : X66 g F σ x = 1 / 4 * (∑ α, ∑ β, ∑ μ, ∑ ν, F x α β * F x μ ν
        * (gup (g x) μ α * pd (fun z => gup (g z) ν β) σ x)
      + ∑ α, ∑ β, ∑ μ, ∑ ν, F x α β * F x μ ν * (gup (g x) ν β * pd (fun z => gup (g z) μ α) σ x)) := by
    simp only [X66, hm, mul_add, sum_add_distrib]
  have hBA : ∑ α, ∑ β, ∑ μ, ∑ ν, F x α β * F x μ ν * (gup (g x) ν β * pd (fun z => gup (g z) μ α) σ x)
      = ∑ α, ∑ β, ∑ μ, ∑ ν, F x α β * F x μ ν * (gup (g x) μ α * pd (fun z => gup (g z) ν β) σ x) := by
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [hFx b a, hFx d c]; ring
  have e1 : ∑ α, ∑ β, ∑ μ, ∑ ν, F x α β * F x μ ν * (gup (g x) μ α * pd (fun z => gup (g z) ν β) σ x)
      = -∑ α, ∑ β, ∑ μ, ∑ ν, ∑ ρ, ∑ τ, F x α β * F x μ ν
          * (gup (g x) μ α * (gup (g x) ν ρ * gup (g x) β τ * pd (fun z => g z ρ τ) σ x)) := by
    simp only [hP, mul_neg, mul_sum, sum_neg_distrib]
  have e2 : row815 g F σ x = -(1 / 2) * ∑ μ, ∑ τ, ∑ ν, ∑ ρ, ∑ α, ∑ β,
      gup (g x) μ α * gup (g x) τ β * F x α β * F x μ ν * gup (g x) ν ρ * pd (fun z => g z ρ τ) σ x := by
    simp only [row815, up62, up2, Matrix.of_apply, sum_mul]
  have e3 : ∑ α, ∑ β, ∑ μ, ∑ ν, ∑ ρ, ∑ τ, F x α β * F x μ ν
        * (gup (g x) μ α * (gup (g x) ν ρ * gup (g x) β τ * pd (fun z => g z ρ τ) σ x))
      = ∑ α, ∑ β, ∑ μ, ∑ ν, ∑ ρ, ∑ τ,
        gup (g x) μ α * gup (g x) τ β * F x α β * F x μ ν * gup (g x) ν ρ * pd (fun z => g z ρ τ) σ x :=
    sum_congr rfl fun α _ => sum_congr rfl fun β _ => sum_congr rfl fun μ _ => sum_congr rfl fun ν _ =>
      sum_congr rfl fun ρ _ => sum_congr rfl fun τ _ => by rw [hGs β τ]; ring
  rw [hX, hBA, e1, e2, sum6_reorder36 fun α β μ ν ρ τ => gup (g x) μ α * gup (g x) τ β * F x α β * F x μ ν
    * gup (g x) ν ρ * pd (fun z => g z ρ τ) σ x, e3]
  ring

theorem row815_contrast36 :
    row815P dField F1424 1 0 = 1 / 2 ∧ row815 dField F1424 1 0 = 0 ∧ ∀ ρ σ τ, B37 F1424 0 ρ σ τ = 0 := by
  refine ⟨?_, ?_, fun ρ σ τ => by simp [B37, F1424, pd_const']⟩
  · simp [row815P, pd_dField, up62, up2, gup_dField0, F1424, Fin.sum_univ_four]
  · simp [row815, pd_dField]

end Rows

theorem eq66Rows : Eq66Rows :=
  ⟨fun _ _ _ _ hU hx hs hg hd hFa hF h60 σ => ⟨row1_36 hg hd hF σ, row2_36 hU hx hFa h60 σ, row3_36 σ,
    row4_36 (hs _ hx) σ, row5_36 hg hd hF σ, row6_36 σ, X66_row815 hU hx hs hg hd (hFa _ hx) σ⟩,
    row815_contrast36⟩

/-! ## (66), (66a) and the equivalence with (57), (57a) -/

section Field

variable {g F : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {x : Pt}

theorem diff_ff36 (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0)
    (hF : ∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) : DifferentiableAt ℝ (ff g F) x := by
  show DifferentiableAt ℝ (fun z => ∑ α, ∑ β, F z α β * up62 g F z α β) x
  exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
    (hF α β).mul (diff_up62 hg hd hF α β)

/-- ϰ_σ = ∂T_σ^ν/∂x_ν − ¼ F_{αβ} F_{μν} ∂(g^{μα} g^{νβ})/∂x_σ, in any coordinates. -/
theorem kap_divT36 (hU : IsOpen U) (hx : x ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0)
    (hFa : ∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) (hF : ∀ α β, DifferentiableAt ℝ (fun z => F z α β) x)
    (h60 : ∀ ρ σ τ, B37 F x ρ σ τ = 0) (σ : Fin 4) :
    kap65 F (div63 (up62 g F)) x σ = divT (T66 g F) σ x - X66 g F σ x := by
  have hff : (fun z => ∑ μ, ∑ ν, up62 g F z μ ν * F z μ ν) = ff g F := funext fun z => by
    simp only [ff]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have hS : ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z σ μ) ν x = -(1 / 4) * pd (ff g F) σ x + X66 g F σ x := by
    rw [row2_36 hU hx hFa h60 σ, row3_36 σ, row4_36 (hs x hx) σ, row5_36 hg hd hF σ, row6_36 σ, hff]
  have hD1 : ∀ ν, pd (fun z => ∑ μ, F z σ μ * up62 g F z μ ν) ν x
      = -pd (fun z => ∑ α, F z σ α * up62 g F z ν α) ν x := fun ν => by
    rw [← pd_neg]
    refine pd_eq_of_eventuallyEq ?_ ν
    filter_upwards [hU.mem_nhds hx] with z hz
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun μ _ => by rw [up62_anti36 (hFa z hz) μ ν]; ring
  have hdff := diff_ff36 hg hd hF
  have e : ∀ ν, pd (T66 g F ν σ) ν x
      = -pd (fun z => ∑ α, F z σ α * up62 g F z ν α) ν x + 1 / 4 * delta σ ν * pd (ff g F) ν x := fun ν => by
    have h1 : DifferentiableAt ℝ (fun z => ∑ α, F z σ α * up62 g F z ν α) x :=
      DifferentiableAt.fun_sum fun α _ => (hF σ α).mul (diff_up62 hg hd hF ν α)
    have h2 : DifferentiableAt ℝ (fun z => -∑ α, F z σ α * up62 g F z ν α) x := h1.neg
    have h3 : DifferentiableAt ℝ (fun z => 1 / 4 * delta σ ν * ff g F z) x := hdff.const_mul _
    show pd (fun y => -∑ α, F y σ α * up62 g F y ν α + 1 / 4 * delta σ ν * ff g F y) ν x = _
    rw [pd_add h2 h3, pd_neg, pd_const_mul hdff]
  have hdivT : divT (T66 g F) σ x
      = -∑ ν, pd (fun z => ∑ α, F z σ α * up62 g F z ν α) ν x + 1 / 4 * pd (ff g F) σ x := by
    simp only [divT, e, sum_add_distrib, sum_neg_distrib]
    arith_congr
    simp [delta]
  rw [row1_36 hg hd hF σ, hS, hdivT, sum_congr rfl fun ν _ => hD1 ν, sum_neg_distrib]
  ring

/-- The second term of (66) = −(the second term of the split row) − ⅛ F_{αβ} F^{αβ} g^{μν} ∂g_{μν}/∂x_σ. -/
theorem t66_eq36 (hU : IsOpen U) (hx : x ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hFx : ∀ α β, F x α β = -F x β α) (σ : Fin 4) :
    t66 g F σ x = -row815 g F σ x - 1 / 8 * ff g F x * ∑ μ, ∑ ν, gup (g x) μ ν * pd (fun z => g z μ ν) σ x := by
  have hFu := up62_anti36 (g := g) hFx
  have hDs : ∀ a b, pd (fun z => g z a b) σ x = pd (fun z => g z b a) σ x := fun a b => pd_symm hU hx hs a b σ
  have hA : ∑ τ, ∑ μ, ∑ ν, gup (g x) τ μ * pd (fun z => g z μ ν) σ x * (-∑ α, F x τ α * up62 g F x ν α)
      = -∑ μ, ∑ τ, ∑ ν, ∑ ρ, up62 g F x μ τ * F x μ ν * gup (g x) ν ρ * pd (fun z => g z ρ τ) σ x := by
    simp only [mul_neg, sum_neg_distrib, mul_sum]
    arith_congr
    conv_lhs => rw [sum4_dcab36]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [hFx c a, hFu b a]; ring
  have hB : ∑ τ, ∑ μ, ∑ ν, gup (g x) τ μ * pd (fun z => g z μ ν) σ x * (1 / 4 * delta τ ν * ff g F x)
      = 1 / 4 * ff g F x * ∑ μ, ∑ ν, gup (g x) μ ν * pd (fun z => g z μ ν) σ x := by
    have e : ∀ τ μ, ∑ ν, gup (g x) τ μ * pd (fun z => g z μ ν) σ x * (1 / 4 * delta τ ν * ff g F x)
        = 1 / 4 * ff g F x * (gup (g x) τ μ * pd (fun z => g z τ μ) σ x) := fun τ μ => by
      rw [sum_eq_single τ (fun ν _ hν => by simp [delta, Ne.symm hν]) (by simp), hDs μ τ]
      simp only [delta, Matrix.of_apply, ite_true]; ring
    simp only [e, ← mul_sum]
  have hT : t66 g F σ x = -(1 / 2) * (∑ τ, ∑ μ, ∑ ν, gup (g x) τ μ * pd (fun z => g z μ ν) σ x
        * (-∑ α, F x τ α * up62 g F x ν α)
      + ∑ τ, ∑ μ, ∑ ν, gup (g x) τ μ * pd (fun z => g z μ ν) σ x * (1 / 4 * delta τ ν * ff g F x)) := by
    simp only [t66, T66, mul_add, sum_add_distrib]
  rw [hT, hA, hB]
  simp only [row815]
  ring

/-- g^{μν} ∂g_{μν}/∂x_σ = 0 where √−g = 1 on an open set (leg 27's (29)). -/
theorem sumgd_zero36 (hU : IsOpen U) (hx : x ∈ U) (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x)
    (hsq : ∀ z ∈ U, sqrtg g z = 1) (σ : Fin 4) : ∑ μ, ∑ ν, gup (g x) μ ν * pd (fun z => g z μ ν) σ x = 0 := by
  have hneg : (g x).det < 0 := by rw [det_eq_of_sqrtg36 (hsq x hx)]; norm_num
  have h := sqrtg_log_deriv hg hneg σ
  have h0 : pd (sqrtg g) σ x = 0 := by
    rw [pd_eq_of_eventuallyEq (h := fun _ => (1 : ℝ)) (Filter.eventually_of_mem (hU.mem_nhds hx) hsq) σ, pd_const']
  rw [h0, mul_zero] at h
  linarith

theorem kap_rhs66_36 (hU : IsOpen U) (hx : x ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0)
    (hFa : ∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) (hF : ∀ α β, DifferentiableAt ℝ (fun z => F z α β) x)
    (h60 : ∀ ρ σ τ, B37 F x ρ σ τ = 0) (σ : Fin 4) :
    kap65 F (div63 (up62 g F)) x σ - (divT (T66 g F) σ x + t66 g F σ x)
      = 1 / 8 * ff g F x * ∑ μ, ∑ ν, gup (g x) μ ν * pd (fun z => g z μ ν) σ x := by
  rw [kap_divT36 hU hx hs hg hd hFa hF h60 σ, t66_eq36 hU hx hs (hFa x hx) σ,
    X66_row815 hU hx hs hg hd (hFa x hx) σ]
  ring

theorem eq66 : Eq66 := by
  refine ⟨fun g F U x hU hx hs hg hd hFa hF h60 => ⟨fun σ => ⟨kap_rhs66_36 hU hx hs hg hd hFa hF h60 σ, ?_⟩,
    fun hsq σ => ?_⟩, fun y => ?_⟩
  · rw [t66_eq36 hU hx hs (hFa x hx) σ, X66_row815 hU hx hs hg hd (hFa x hx) σ]
  · have h := kap_rhs66_36 hU hx hs hg hd hFa hF h60 σ
    rw [sumgd_zero36 hU hx hg hsq σ, mul_zero] at h
    linarith
  · have hB : ∀ ρ σ τ, B37 F14 y ρ σ τ = 0 := fun ρ σ τ => by simp [B37, F14, pd_const']
    refine ⟨hB, ?_⟩
    have hgd : ∀ μ ν, DifferentiableAt ℝ (fun z => gE z μ ν) y := fun μ ν => (gE_smooth μ ν).differentiable (by simp) y
    have hFd : ∀ α β, DifferentiableAt ℝ (fun z => F14 z α β) y := fun α β => by
      simp only [F14]; exact differentiableAt_const _
    have hff : ff gE F14 y = -2 * Real.exp (-y 3) := by
      simp [ff, up62_gE_F14, F14, Fin.sum_univ_four]; ring
    have hsum : ∑ μ, ∑ ν, gup (gE y) μ ν * pd (fun z => gE z μ ν) 3 y = 1 := by
      simp [gup_gE, pd_gE, Fin.sum_univ_four, ← Real.exp_add]
    rw [kap_rhs66_36 isOpen_univ (Set.mem_univ y) (fun z _ => gE_symm z) hgd
      (by rw [gE_det]; exact neg_ne_zero.2 (Real.exp_pos _).ne') (fun z _ => F14_anti z) hFd hB 3, hff, hsum]
    ring

/-- The second term of (57) for every array T: ∂g^{μν}/∂x_σ T_{μν} = −g^{μϱ} ∂g_{ϱτ}/∂x_σ T_μ^τ. -/
theorem dgT_eq36 (hU : IsOpen U) (hx : x ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (σ : Fin 4) : dgT g T σ x = -∑ μ, ∑ ρ, ∑ τ, gup (g x) μ ρ * pd (fun z => g z ρ τ) σ x * T τ μ x := by
  have hGs : ∀ a b, gup (g x) a b = gup (g x) b a := gup_symm (g x) (hs x hx)
  have hc : ∀ α τ, ∑ ν, g x α ν * gup (g x) ν τ = if α = τ then 1 else 0 := fun α τ => by
    rw [← g_gup (g x) hd α τ]; exact sum_congr rfl fun ν _ => by rw [hGs ν τ]
  have hP : ∀ a b, gdu g σ x a b = -∑ ρ, ∑ τ, gup (g x) a ρ * gup (g x) b τ * pd (fun z => g z ρ τ) σ x :=
    fun a b => dgup_symm hU hx hs hg hd (Pi.single σ 1) a b
  have key : ∀ μ, ∑ ν, gdu g σ x μ ν * Tlow g T μ ν x
      = -∑ ρ, ∑ τ, gup (g x) μ ρ * pd (fun z => g z ρ τ) σ x * T τ μ x := fun μ => by
    simp only [hP, Tlow, neg_mul, sum_neg_distrib, sum_mul, mul_sum]
    arith_congr
    rw [sum_move4]
    have h : ∀ α ρ τ, ∑ ν, gup (g x) μ ρ * gup (g x) ν τ * pd (fun z => g z ρ τ) σ x * (g x α ν * T α μ x)
        = gup (g x) μ ρ * pd (fun z => g z ρ τ) σ x * T α μ x * ∑ ν, g x α ν * gup (g x) ν τ :=
      fun α ρ τ => by rw [mul_sum]; exact sum_congr rfl fun ν _ => by ring
    simp only [h, hc, mul_ite, mul_one, mul_zero]
    rw [sum_rot3]
    simp only [sum_ite_eq', mem_univ, ite_true]
  simp only [dgT, key, sum_neg_distrib]

theorem t66_half_dgT36 (hU : IsOpen U) (hx : x ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) (hd : (g x).det ≠ 0) (σ : Fin 4) :
    t66 g F σ x = 1 / 2 * dgT g (T66 g F) σ x := by
  rw [dgT_eq36 hU hx hs hg hd (T66 g F) σ]
  simp only [t66]
  ring

theorem Tup_symm36 (hsx : ∀ μ ν, g x μ ν = g x ν μ) (α β : Fin 4) :
    Tup g (T66 g F) α β x = Tup g (T66 g F) β α x := by
  have hGs : ∀ a b, gup (g x) a b = gup (g x) b a := gup_symm (g x) hsx
  have e : ∀ a b, Tup g (T66 g F) a b x
      = -(∑ s, ∑ c, ∑ p, ∑ q, gup (g x) s b * F x s c * gup (g x) a p * gup (g x) c q * F x p q)
        + 1 / 4 * ff g F x * gup (g x) a b := fun a b => by
    have h1 : Tup g (T66 g F) a b x = ∑ s, gup (g x) s b * (-∑ c, F x s c * up62 g F x a c)
        + ∑ s, gup (g x) s b * (1 / 4 * delta s a * ff g F x) := by
      simp only [Tup, T66, mul_add, sum_add_distrib]
    have h2 : ∑ s, gup (g x) s b * (1 / 4 * delta s a * ff g F x) = 1 / 4 * ff g F x * gup (g x) a b := by
      rw [sum_eq_single a (fun s _ hs => by simp [delta, hs]) (by simp)]
      simp only [delta, Matrix.of_apply, ite_true]; ring
    have h3 : ∑ s, gup (g x) s b * (-∑ c, F x s c * up62 g F x a c)
        = -(∑ s, ∑ c, ∑ p, ∑ q, gup (g x) s b * F x s c * gup (g x) a p * gup (g x) c q * F x p q) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [up62, up2, Matrix.of_apply, mul_neg, mul_sum]
      arith_congr
      exact sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    rw [h1, h2, h3]
  have hQ : ∑ s, ∑ c, ∑ p, ∑ q, gup (g x) s β * F x s c * gup (g x) α p * gup (g x) c q * F x p q
      = ∑ s, ∑ c, ∑ p, ∑ q, gup (g x) s α * F x s c * gup (g x) β p * gup (g x) c q * F x p q := by
    conv_lhs => rw [sum_swap_pairs]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [hGs c β, hGs α a, hGs d b]; ring
  rw [e α β, e β α, hQ, hGs α β]

theorem eq66Equiv : Eq66Equiv := by
  refine ⟨fun g F U x hU hx hs hg hd σ => t66_half_dgT36 hU hx hs hg hd σ, fun g F x hsx α β => Tup_symm36 hsx α β,
    fun g F U x hU hx hs hg hd hFa hF h60 hsq => ?_⟩
  have hk : ∀ σ, kap65 F (div63 (up62 g F)) x σ = divT (T66 g F) σ x + 1 / 2 * dgT g (T66 g F) σ x := fun σ => by
    rw [(eq66.1 g F U x hU hx hs hg hd hFa hF h60).2 hsq σ, t66_half_dgT36 hU hx hs hg hd σ]
  have hr : ∀ σ, 1 / 2 * dgT g (T66 g F) σ x = -rhs57a g (T66 g F) σ x := fun σ =>
    eq57a.2.1 U g (T66 g F) x hU hx hs hg hd (fun α β => Tup_symm36 (hs x hx) α β) σ
  refine ⟨by simp only [hk], fun h σ => ?_, fun h σ => ?_⟩
  · have h' := h σ
    rw [hk, hr] at h'
    linarith
  · rw [hk, hr, h σ]; ring

end Field

/-! ## Further lemmas -/

/-- An array: F_{11} = x₁, every other component 0. -/
noncomputable def F11r : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.of fun i j => if i = 0 ∧ j = 0 then z 0 else 0

theorem pd_F11r (a b c : Fin 4) (x : Pt) :
    pd (fun z => F11r z a b) c x = if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0 := by
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [F11r, Matrix.of_apply, and_self, ite_true, pd_coord']
    by_cases hc : c = 0 <;> simp [hc, eq_comm]
  · have e : (fun z => F11r z a b) = fun _ => (0 : ℝ) := funext fun z => by simp [F11r, h]
    rw [e, pd_const']
    split_ifs with hh
    · exact absurd ⟨hh.1, hh.2.1⟩ h
    · rfl

/-- For `Eq60a`: the antisymmetry of F at x alone does not give (60) at all 64 triples from the four rows of (60a). For
F_{11} = x₁ at the origin, F = 0 there, the four rows vanish, and the left side of (60) at (ϱ, σ, τ) = (1, 1, 1)
is 3. -/
theorem eq60a_needs_local_antisym : ¬ ∀ (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), (∀ μ ν, F x μ ν = -F x ν μ) →
    ((∀ ρ σ τ, B37 F x ρ σ τ = 0) ↔ ∀ k, row60a F x k = 0) := by
  intro h
  have ha : ∀ μ ν, F11r 0 μ ν = -F11r 0 ν μ := fun μ ν => by simp [F11r]
  have hr : ∀ k, row60a F11r 0 k = 0 := fun k => by
    rw [row60a_eq]; fin_cases k <;> simp [B37, pd_F11r]
  have h3 := ((h F11r 0 ha).2 hr) 0 0 0
  simp [B37, pd_F11r] at h3
  norm_num at h3

/-- The nonsymmetric case: F_{13} = x₁ = −F_{31}, F_{23} = 1 = −F_{32} (Lean's indices 0, 2 and 1, 2), every other
component 0. -/
noncomputable def FQr : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => !![0, 0, z 0, 0; 0, 0, 1, 0; -z 0, -1, 0, 0; 0, 0, 0, 0]

theorem pd_FQr (a b c : Fin 4) (x : Pt) :
    pd (fun z => FQr z a b) c x = if a = 0 ∧ b = 2 ∧ c = 0 then 1 else if a = 2 ∧ b = 0 ∧ c = 0 then -1 else 0 := by
  have hp : pd (fun z : Pt => z 0) c x = if c = 0 then 1 else 0 := by
    rw [pd_coord']; by_cases hc : c = 0 <;> simp [hc, eq_comm]
  have hn : pd (fun z : Pt => -z 0) c x = if c = 0 then -1 else 0 := by
    rw [pd_neg (fun z : Pt => z 0) c, hp]; split_ifs <;> simp
  fin_cases a <;> fin_cases b <;> simp [FQr, pd_const', hp, hn]

theorem FQr_anti (z : Pt) (μ ν : Fin 4) : FQr z μ ν = -FQr z ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [FQr]

theorem FQr_diff (α β : Fin 4) (x : Pt) : DifferentiableAt ℝ (fun z => FQr z α β) x := by
  fin_cases α <;> fin_cases β <;> simp [FQr] <;> fun_prop

/-- For `Eq66Rows`: the symmetry of g cannot be dropped from the "aus Symmetriegründen" row without replacement. For leg
32's constant `Gup1` (det 1, not symmetric) and `FQr` (antisymmetric everywhere, differentiable, (60) at all 64
triples), at the origin with σ = 1 the left side of the row is 0 and its bracket form ½. -/
theorem eq66Rows_needs_symm : ¬ ∀ (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : Pt), IsOpen U → x ∈ U →
    (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → (g x).det ≠ 0 →
    (∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) → (∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) →
    (∀ ρ σ τ, B37 F x ρ σ τ = 0) → ∀ σ,
      -(1 / 2) * ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x
        = -(1 / 4) * (∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x
          + ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * pd (fun z => F z α β) σ x * F x μ ν) := by
  intro h
  have h60 : ∀ ρ σ τ, B37 FQr 0 ρ σ τ = 0 := fun ρ σ τ => by
    simp only [B37, pd_FQr]; fin_cases ρ <;> fin_cases σ <;> fin_cases τ <;> simp
  have h1 := h (fun _ => Gup1) FQr Set.univ 0 isOpen_univ trivial (fun _ _ => differentiableAt_const _)
    (by simp [Gup1_det]) (fun z _ => FQr_anti z) (fun α β => FQr_diff α β 0) h60 0
  simp only [gup_apply, Gup1_inv, pd_FQr, Fin.sum_univ_four] at h1
  simp [Gup1Inv, FQr] at h1

/-- A field: diag(−1, −1 − x₁, −1, 1), leg 27's `dField` with the perturbation moved from the first diagonal place to
the second. -/
noncomputable def dField2 : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![-1, -1 - z 0, -1, 1]

/-- A six-vector: F_{24} = 1 = −F_{42} (Lean's indices 1, 3), every other component 0. -/
def F24r : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun _ => !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, -1, 0, 0]

theorem pd_dField2 (a b c : Fin 4) (x : Pt) :
    pd (fun z => dField2 z a b) c x = if a = 1 ∧ b = 1 ∧ c = 0 then -1 else 0 := by
  have hl : pd (fun z : Pt => -1 - z 0) c x = if c = 0 then -1 else 0 := by
    rw [pd_lin]; by_cases hc : c = 0 <;> simp [hc, eq_comm]
  fin_cases a <;> fin_cases b <;> simp [dField2, pd_const', hl]

theorem gup_dField2_0 : gup (dField2 0) = diagonal ![-1, -1, -1, 1] := by
  have h : dField2 0 * diagonal ![-1, -1, -1, 1] = 1 := by
    rw [dField2, diagonal_mul_diagonal, ← diagonal_one]
    arith_congr; ext i; fin_cases i <;> simp
  rw [gup_eq, inv_eq_right_inv h, diagonal_transpose]

/-- On the row of p. 815: no assignment of free and summed indices repairs the printed ∂g_{στ}/∂x_σ. For `dField2` and
`F24r` (antisymmetric, constant, so (60) holds), at the origin every ∂g_{στ}/∂x_σ is 0, so the printed row is 0 for
every ϱ, while the second term of the split row, ¼ F_{αβ} F_{μν} ∂(g^{μα} g^{νβ})/∂x_σ, is ½ at σ = 1, as is the row
with ∂g_{ϱτ}. -/
theorem row815P_unrepairable :
    (∀ σ τ, pd (fun z => dField2 z σ τ) σ 0 = 0) ∧ (∀ ρ, row815P dField2 F24r ρ 0 = 0)
    ∧ row815 dField2 F24r 0 0 = 1 / 2 ∧ X66 dField2 F24r 0 0 = 1 / 2 := by
  have hz : ∀ σ τ, pd (fun z => dField2 z σ τ) σ 0 = 0 := fun σ τ => by
    rw [pd_dField2]; rw [ite_eq_right_iff]; rintro ⟨rfl, -, h⟩; exact absurd h (by decide)
  have hr : row815 dField2 F24r 0 0 = 1 / 2 := by
    simp [row815, pd_dField2, up62, up2, gup_dField2_0, F24r, Fin.sum_univ_four]
  refine ⟨hz, fun ρ => ?_, hr, ?_⟩
  · simp only [row815P, hz, mul_zero, sum_const_zero]
  · have hs : ∀ z ∈ (Set.univ : Set Pt), ∀ μ ν, dField2 z μ ν = dField2 z ν μ := fun z _ μ ν => by
      by_cases h : μ = ν
      · subst h; rfl
      · simp [dField2, h, Ne.symm h]
    have hg : ∀ μ ν, DifferentiableAt ℝ (fun z => dField2 z μ ν) 0 := fun μ ν => by
      fin_cases μ <;> fin_cases ν <;> simp [dField2]
      all_goals fun_prop
    have hd : (dField2 0).det ≠ 0 := by simp [dField2, det_diagonal, Fin.prod_univ_four]
    have hFx : ∀ α β, F24r 0 α β = -F24r 0 β α := fun α β => by fin_cases α <;> fin_cases β <;> simp [F24r]
    rw [X66_row815 isOpen_univ trivial hs hg hd hFx 0, hr]

/-- The summed reading of the printed (60) under the convention of p. 781: ϱ occurs twice in the third term and is
summed there, ∂F_{ϱσ}/∂x_τ + ∂F_{στ}/∂x_ϱ + Σ_r ∂F_{τr}/∂x_r, a family that is no tensor equation. -/
noncomputable def P60Sum (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (ρ σ τ : Fin 4) : ℝ :=
  pd (fun z => F z ρ σ) τ y + pd (fun z => F z σ τ) ρ y + ∑ r, pd (fun z => F z τ r) r y

/-- (59) does not give the printed (60) in its summed reading. For `phiC`, at every point, the summed form at (ϱ, σ, τ)
= (1, 2, 3) is 1, while (60) there is 0. -/
theorem printed60_sum_false (y : Pt) : P60Sum (rot36 phiC) y 0 1 2 = 1 ∧ B37 (rot36 phiC) y 0 1 2 = 0 := by
  have f : ∀ a b, (fun z => rot36 phiC z a b)
      = fun z => (if a = 2 ∧ b = 0 then z 0 else 0) - (if b = 2 ∧ a = 0 then z 0 else 0) :=
    fun a b => funext fun z => rot36_phiC z a b
  have f01 : (fun z => rot36 phiC z 0 1) = fun _ => (0 : ℝ) := funext fun z => by simp [rot36_phiC]
  have f12 : (fun z => rot36 phiC z 1 2) = fun _ => (0 : ℝ) := funext fun z => by simp [rot36_phiC]
  have f20 : (fun z => rot36 phiC z 2 0) = fun z : Pt => z 0 := funext fun z => by simp [rot36_phiC]
  have f21 : (fun z => rot36 phiC z 2 1) = fun _ => (0 : ℝ) := funext fun z => by simp [rot36_phiC]
  have f22 : (fun z => rot36 phiC z 2 2) = fun _ => (0 : ℝ) := funext fun z => by simp [rot36_phiC]
  have f23 : (fun z => rot36 phiC z 2 3) = fun _ => (0 : ℝ) := funext fun z => by simp [rot36_phiC]
  refine ⟨?_, (eq60.2.2.2 y).2⟩
  simp only [P60Sum, Fin.sum_univ_four, f01, f12, f20, f21, f22, f23, pd_const', pd_coord']
  norm_num

/-- √−g = 1 is a sufficient choice, not a necessary one. Where √−g is a positive constant c on an open set U containing
x (any value), the left side of (63) at x is the divergence of (40), and (66) holds at x, under the hypotheses of `Eq63`
and `Eq66` with √−g = c for √−g = 1. -/
theorem eq63_eq66_const_volume (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : Pt) (c : ℝ) (hc : 0 < c)
    (hU : IsOpen U) (hx : x ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (hsq : ∀ z ∈ U, sqrtg g z = c)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x)
    (hFa : ∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) (hF : ∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) :
    (∀ μ, div63 (up62 g F) x μ = ∑ β, ext38 g (up62 g F) x μ β β)
    ∧ ((∀ ρ σ τ, B37 F x ρ σ τ = 0) →
      ∀ σ, kap65 F (div63 (up62 g F)) x σ = divT (T66 g F) σ x + t66 g F σ x) := by
  have hneg : (g x).det < 0 := by
    have h := hsq x hx
    simp only [sqrtg] at h
    have hp : 0 < Real.sqrt (-(g x).det) := h ▸ hc
    linarith [Real.sqrt_pos.1 hp]
  have hd : (g x).det ≠ 0 := hneg.ne
  have hloc : ∀ᶠ z in nhds x, sqrtg g z = c := Filter.eventually_of_mem (hU.mem_nhds hx) hsq
  refine ⟨fun μ => ?_, fun h60 σ => ?_⟩
  · have h40 := (eq40 g U x (up62 g F) hU hx hs hg hneg (diff_up62 hg hd hF) (up62_anti36 (hFa x hx)) μ).2
    rw [h40, hsq x hx]
    have e : ∀ β, pd (fun z => sqrtg g z * up62 g F z μ β) β x = c * pd (fun z => up62 g F z μ β) β x := fun β => by
      rw [pd_eq_of_eventuallyEq (h := fun z => c * up62 g F z μ β)
        (hloc.mono fun z hz => by simp only [hz]) β]
      exact pd_const_mul (diff_up62 hg hd hF μ β) c β
    simp only [e, ← mul_sum, div63]
    field_simp
  · have h0 : pd (sqrtg g) σ x = 0 := by
      rw [pd_eq_of_eventuallyEq (h := fun _ => c) hloc σ, pd_const']
    have hl := sqrtg_log_deriv hg hneg σ
    rw [h0, mul_zero] at hl
    have hz : ∑ μ, ∑ ν, gup (g x) μ ν * pd (fun z => g z μ ν) σ x = 0 := by linarith
    have hr := kap_rhs66_36 hU hx hs hg hd hFa hF h60 σ
    rw [hz, mul_zero] at hr
    linarith

/-- A six-vector: F_{34} = 1 = −F_{43} (Lean's indices 2, 3), every other component 0. -/
def F34r : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun _ => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

theorem up62_gR_F34r (z : Pt) (μ ν : Fin 4) :
    up62 gR F34r z μ ν = if μ = 2 ∧ ν = 3 then -1 else if μ = 3 ∧ ν = 2 then 1 else 0 := by
  simp only [up62, up2, Matrix.of_apply, gup_gR, F34r, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp

/-- The hypotheses of `Eq66Equiv`'s third clause are met by a metric that is not constant, with a nonzero field and
nonzero T_σ^ν: leg 33's `gR` = diag(−e^{x₁}, −e^{−x₁}, −1, 1) (√−g = 1 everywhere) with `F34r`; ϰ_σ = 0 and (57a) holds
for (66a) at every point, with T_4^4 = ½. -/
theorem eq66Equiv_witness_gR :
    pd (fun z => gR z 0 0) 0 0 ≠ 0 ∧ (∀ x ρ σ τ, B37 F34r x ρ σ τ = 0) ∧ T66 gR F34r 3 3 0 = 1 / 2
    ∧ ∀ x σ, kap65 F34r (div63 (up62 gR F34r)) x σ = 0
      ∧ divT (T66 gR F34r) σ x = rhs57a gR (T66 gR F34r) σ x := by
  have hk : ∀ x σ, kap65 F34r (div63 (up62 gR F34r)) x σ = 0 := fun x σ => by
    have e : ∀ μ ν, (fun z => up62 gR F34r z μ ν)
        = fun _ => (if μ = 2 ∧ ν = 3 then -1 else if μ = 3 ∧ ν = 2 then 1 else 0 : ℝ) :=
      fun μ ν => funext fun z => up62_gR_F34r z μ ν
    simp only [kap65, div63, e, pd_const', sum_const_zero, mul_zero]
  refine ⟨?_, fun x ρ σ τ => by simp [B37, F34r, pd_const'], ?_, fun x σ => ⟨hk x σ, ?_⟩⟩
  · rw [pd_gR]; simp
  · simp [T66, ff, up62_gR_F34r, F34r, delta, Fin.sum_univ_four]
    norm_num
  · have h := (eq66Equiv.2.2 gR F34r Set.univ x isOpen_univ trivial (fun z _ => gR_symm z)
      (fun μ ν => (gR_smooth μ ν).differentiable (by simp) x) (by rw [gR_det]; norm_num)
      (fun z _ μ ν => by fin_cases μ <;> fin_cases ν <;> simp [F34r])
      (fun α β => by simp only [F34r]; exact differentiableAt_const _)
      (fun ρ σ τ => by simp [B37, F34r, pd_const']) (fun z _ => sqrtg_gR z)).2
    exact h.1 (fun σ => hk x σ) σ

end Einstein1916.Grundlage
