import EinsteinFormal.Kosmologie1917.Statements59c
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Proofs: *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 1, pp. 142–143, leg 59c

Proves `eqStars143 : EqStars143` of `Statements59c.lean`.

Proof layout:
1. Elementary 3D Euclidean inequalities for `norm3`, `dist3`, and `cube3`.
2. Algebraic identities and asymptotic limits for the shell parameters `starR`, `starW`, `starH`, `starA`, `starB`.
3. Lattice membership characterization (`mem_shellStars_iff`), disjointness across shells, and minimum separation.
4. Discrete lattice counting: 1D integer interval bounds, 3D cube lower/upper bounds, and the coordinate-projection
   shell counting bound (`card_shell_cone_le`) which simultaneously yields:
   - the total mass upper bound `shellMass m n ≤ 600 * starW n`,
   - the wide-cube decay on `starB n`, and
   - the intermediate-zone bound for the 3D discrete Newtonian potential.
5. Exact 3D discrete Newtonian potential summability and decay to 0 outside the excluded balls `dist3 x p < 2^n`.
6. Convergence of the radial Gauss potential `starGaussPot K m r` via monotone boundedness.
-/

set_option autoImplicit false

namespace Einstein1917.Kosmologie

open Filter Topology Finset MeasureTheory
open scoped BigOperators

/-! ## 1. Elementary 3D Euclidean geometry -/

lemma norm3_nonneg (x : Pt3) : 0 ≤ norm3 x := Real.sqrt_nonneg _

lemma norm3_sq (x : Pt3) : norm3 x ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := by
  unfold norm3
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

lemma norm3_sq_expand (x : Pt3) : norm3 x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [norm3_sq, Fin.sum_univ_three]

lemma abs_le_norm3 (x : Pt3) (i : Fin 3) : |x i| ≤ norm3 x := by
  have h1 : (x i) ^ 2 ≤ norm3 x ^ 2 := by
    rw [norm3_sq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have h2 : |x i| ^ 2 ≤ (norm3 x) ^ 2 := by simpa [sq_abs] using h1
  nlinarith [abs_nonneg (x i), norm3_nonneg x]

lemma exists_coord_ge_half_norm3 (x : Pt3) : ∃ i : Fin 3, norm3 x / 2 ≤ |x i| := by
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hn : 0 ≤ norm3 x := norm3_nonneg x
  have hsq : norm3 x ^ 2 = |x 0| ^ 2 + |x 1| ^ 2 + |x 2| ^ 2 := by
    rw [norm3_sq_expand, sq_abs, sq_abs, sq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]

lemma dist3_nonneg (x y : Pt3) : 0 ≤ dist3 x y := norm3_nonneg _

lemma dist3_comm (x y : Pt3) : dist3 x y = dist3 y x := by
  unfold dist3 norm3
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma abs_sub_le_dist3 (x y : Pt3) (i : Fin 3) : |x i - y i| ≤ dist3 x y :=
  abs_le_norm3 (fun j => x j - y j) i

lemma dist3_pos_of_ne {x y : Pt3} (hne : x ≠ y) : 0 < dist3 x y := by
  have hne' : ∃ i : Fin 3, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hne' with ⟨i, hi⟩
  have hpos : 0 < |x i - y i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  exact lt_of_lt_of_le hpos (abs_sub_le_dist3 x y i)

lemma dist3_le_of_cube {x p : Pt3} {a : ℝ} (ha : 0 ≤ a) (hp : p ∈ cube3 x a) : dist3 p x ≤ a := by
  have h0 : (p 0 - x 0) ^ 2 ≤ (a / 2) ^ 2 := by
    have := hp 0
    rw [← sq_abs]
    nlinarith [abs_nonneg (p 0 - x 0)]
  have h1 : (p 1 - x 1) ^ 2 ≤ (a / 2) ^ 2 := by
    have := hp 1
    rw [← sq_abs]
    nlinarith [abs_nonneg (p 1 - x 1)]
  have h2 : (p 2 - x 2) ^ 2 ≤ (a / 2) ^ 2 := by
    have := hp 2
    rw [← sq_abs]
    nlinarith [abs_nonneg (p 2 - x 2)]
  have hsq : dist3 p x ^ 2 ≤ a ^ 2 := by
    unfold dist3
    rw [norm3_sq_expand]
    nlinarith
  nlinarith [dist3_nonneg p x]

lemma norm3_add_le (x y : Pt3) : norm3 (fun i => x i + y i) ≤ norm3 x + norm3 y := by
  have hcs : (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 ≤
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
               sq_nonneg (x 0 * y 2 - x 2 * y 0),
               sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  have hdot : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 ≤ norm3 x * norm3 y := by
    have hprod : (norm3 x * norm3 y) ^ 2 =
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
      rw [mul_pow, norm3_sq_expand, norm3_sq_expand]
    nlinarith [mul_nonneg (norm3_nonneg x) (norm3_nonneg y)]
  have hsq : norm3 (fun i => x i + y i) ^ 2 ≤ (norm3 x + norm3 y) ^ 2 := by
    rw [norm3_sq_expand]
    have hx := norm3_sq_expand x
    have hy := norm3_sq_expand y
    nlinarith
  nlinarith [norm3_nonneg (fun i => x i + y i), norm3_nonneg x, norm3_nonneg y]

lemma norm3_sub_le_dist3 (x y : Pt3) : norm3 x - norm3 y ≤ dist3 x y := by
  have h : norm3 x = norm3 (fun i => (x i - y i) + y i) := by
    congr 1; ext i; ring
  have hle := norm3_add_le (fun i => x i - y i) y
  rw [← h] at hle
  change norm3 x - norm3 y ≤ norm3 (fun i => x i - y i)
  linarith

lemma abs_norm3_sub_le_dist3 (x y : Pt3) : |norm3 x - norm3 y| ≤ dist3 x y := by
  rw [abs_le]
  constructor
  · have := norm3_sub_le_dist3 y x
    rw [dist3_comm] at this
    linarith
  · exact norm3_sub_le_dist3 x y

lemma dist3_triangle (x y z : Pt3) : dist3 x z ≤ dist3 x y + dist3 y z := by
  have h : (fun i => x i - z i) = (fun i => (x i - y i) + (y i - z i)) := by
    ext i; ring
  unfold dist3
  rw [h]
  exact norm3_add_le _ _

/-! ## 2. Shell parameters -/

lemma starR_pos (n : ℕ) : 0 < starR n := by unfold starR; positivity
lemma starW_pos (n : ℕ) : 0 < starW n := by unfold starW; positivity
lemma starA_pos (n : ℕ) : 0 < starA n := by unfold starA; positivity
lemma starB_pos (n : ℕ) : 0 < starB n := by unfold starB; positivity

lemma starH_pos {m : ℝ} (hm : 0 < m) (n : ℕ) : 0 < starH m n := by
  unfold starH
  exact mul_pos (Real.rpow_pos_of_pos hm _) (by positivity)

lemma starH_cube {m : ℝ} (hm : 0 < m) (n : ℕ) : starH m n ^ 3 = m * starR n ^ 2 := by
  unfold starH starR
  rw [mul_pow]
  have hm3 : (m ^ ((1 : ℝ) / 3)) ^ 3 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    norm_num
  rw [hm3]
  have h2 : ((2 : ℝ) ^ (10 * n)) ^ 3 = ((2 : ℝ) ^ (15 * n)) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  rw [h2]

lemma starW_le_starR (n : ℕ) : starW n ≤ starR n := by
  unfold starW starR
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

lemma starR_succ (n : ℕ) : starR (n + 1) = 32768 * starR n := by
  unfold starR
  have : 15 * (n + 1) = 15 * n + 15 := by ring
  rw [this, pow_add]
  norm_num
  ring

lemma starW_succ (n : ℕ) : starW (n + 1) = 4096 * starW n := by
  unfold starW
  have : 12 * (n + 1) = 12 * n + 12 := by ring
  rw [this, pow_add]
  norm_num
  ring

lemma starR_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : starR n₁ ≤ starR n₂ := by
  unfold starR
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

lemma starW_div_starR (n : ℕ) : starW n / starR n = ((1 : ℝ) / 8) ^ n := by
  unfold starW starR
  have h1 : (2 : ℝ) ^ (12 * n) = ((2 : ℝ) ^ 12) ^ n := by rw [← pow_mul]
  have h2 : (2 : ℝ) ^ (15 * n) = ((2 : ℝ) ^ 15) ^ n := by rw [← pow_mul]
  rw [h1, h2, ← div_pow]
  congr 1
  norm_num

lemma starA_div_starR (n : ℕ) : starA n / starR n = ((1 : ℝ) / 16) ^ n := by
  unfold starA starR
  have h1 : (2 : ℝ) ^ (11 * n) = ((2 : ℝ) ^ 11) ^ n := by rw [← pow_mul]
  have h2 : (2 : ℝ) ^ (15 * n) = ((2 : ℝ) ^ 15) ^ n := by rw [← pow_mul]
  rw [h1, h2, ← div_pow]
  congr 1
  norm_num

lemma starB_div_starR (n : ℕ) : starB n / starR n = ((1 : ℝ) / 2) ^ n := by
  unfold starB starR
  have h1 : (2 : ℝ) ^ (14 * n) = ((2 : ℝ) ^ 14) ^ n := by rw [← pow_mul]
  have h2 : (2 : ℝ) ^ (15 * n) = ((2 : ℝ) ^ 15) ^ n := by rw [← pow_mul]
  rw [h1, h2, ← div_pow]
  congr 1
  norm_num

lemma starA_div_starH {m : ℝ} (hm : 0 < m) (n : ℕ) :
    starA n / starH m n = (2 : ℝ) ^ n / m ^ ((1 : ℝ) / 3) := by
  unfold starA starH
  have h1 : (2 : ℝ) ^ (11 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) := by
    rw [← pow_add]; congr 1; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (10 * n) := by positivity
  have hmpos : (0 : ℝ) < m ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm _
  rw [h1]
  field_simp

lemma starA_lt_quarter_starW {n : ℕ} (hn : 3 ≤ n) : starA n < starW n / 4 := by
  unfold starA starW
  have h : (2 : ℝ) ^ (12 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ (11 * n) := by
    rw [← pow_add]; congr 1; ring
  have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [h]
  nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (11 * n) by positivity]

lemma starB_le_eighth_starR {n : ℕ} (hn : 4 ≤ n) : starB n ≤ starR n / 16 := by
  unfold starB starR
  have h : (2 : ℝ) ^ (15 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ (14 * n) := by
    rw [← pow_add]; congr 1; ring
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [h]
  nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (14 * n) by positivity]

lemma tendsto_starA_div_starH {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n => starA n / starH m n) atTop atTop := by
  have heq : (fun n => starA n / starH m n) = (fun n => (2 : ℝ) ^ n * (m ^ ((1 : ℝ) / 3))⁻¹) := by
    ext n; rw [starA_div_starH hm, div_eq_mul_inv]
  rw [heq]
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr (Real.rpow_pos_of_pos hm _)) h2

lemma tendsto_starA_div_starR : Tendsto (fun n => starA n / starR n) atTop (𝓝 0) := by
  simp_rw [starA_div_starR]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma tendsto_starB_div_starR : Tendsto (fun n => starB n / starR n) atTop (𝓝 0) := by
  simp_rw [starB_div_starR]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-! ## 3. Lattice membership, disjointness, and minimum separation -/

lemma latPt_injective {h : ℝ} (hh : 0 < h) : Function.Injective (latPt h) := by
  intro k₁ k₂ heq
  ext i
  have hi := congr_fun heq i
  simp only [latPt] at hi
  have := mul_right_cancel₀ hh.ne' hi
  exact_mod_cast this

lemma mem_box3_iff (B : ℕ) (k : Fin 3 → ℤ) :
    k ∈ box3 B ↔ ∀ i : Fin 3, -(B : ℤ) ≤ k i ∧ k i ≤ (B : ℤ) := by
  simp [box3, Fintype.mem_piFinset, Finset.mem_Icc]

lemma mem_shellIdx_iff {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (k : Fin 3 → ℤ) :
    k ∈ shellIdx m n ↔
      starR n ≤ norm3 (latPt (starH m n) k) ∧ norm3 (latPt (starH m n) k) ≤ starR n + starW n := by
  have hn0 : n ≠ 0 := by omega
  simp only [shellIdx, hn0, ↓reduceIte, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [mem_box3_iff]
    intro i
    have hh : 0 < starH m n := starH_pos hm n
    have habs : |(k i : ℝ)| * starH m n ≤ 2 * starR n := by
      have h1 : |(k i : ℝ) * starH m n| ≤ norm3 (latPt (starH m n) k) :=
        abs_le_norm3 (latPt (starH m n) k) i
      rw [abs_mul, abs_of_pos hh] at h1
      linarith [h.2, starW_le_starR n]
    have hdiv : |(k i : ℝ)| ≤ 2 * starR n / starH m n := (le_div_iff₀ hh).mpr habs
    have hceil : |(k i : ℝ)| ≤ (Nat.ceil (2 * starR n / starH m n) : ℝ) :=
      le_trans hdiv (Nat.le_ceil _)
    rw [abs_le] at hceil
    constructor
    · have h1 : ((-(Nat.ceil (2 * starR n / starH m n) : ℤ) : ℤ) : ℝ) ≤ (k i : ℝ) := by
        simpa using hceil.1
      exact_mod_cast h1
    · exact_mod_cast hceil.2

lemma mem_shellStars_iff {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (p : Pt3) :
    p ∈ shellStars m n ↔
      ∃ k : Fin 3 → ℤ, p = latPt (starH m n) k ∧ starR n ≤ norm3 p ∧ norm3 p ≤ starR n + starW n := by
  simp only [shellStars, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, rfl, (mem_shellIdx_iff hm hn k).mp hk⟩
  · rintro ⟨k, rfl, h1, h2⟩
    exact ⟨k, (mem_shellIdx_iff hm hn k).mpr ⟨h1, h2⟩, rfl⟩

lemma shellStars_zero (m : ℝ) : shellStars m 0 = ∅ := by
  simp [shellStars, shellIdx]

lemma shellStars_card_eq_idx {m : ℝ} (hm : 0 < m) (n : ℕ) :
    (shellStars m n).card = (shellIdx m n).card :=
  Finset.card_image_of_injective _ (latPt_injective (starH_pos hm n))

lemma shellStars_norm_bounds {m : ℝ} (hm : 0 < m) {n : ℕ} {p : Pt3} (hp : p ∈ shellStars m n) :
    1 ≤ n ∧ starR n ≤ norm3 p ∧ norm3 p ≤ starR n + starW n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [shellStars_zero] at hp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rcases (mem_shellStars_iff hm hn p).mp hp with ⟨_, _, h1, h2⟩
    exact ⟨hn, h1, h2⟩

lemma shellStars_disjoint {m : ℝ} (hm : 0 < m) {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) :
    Disjoint (shellStars m n₁) (shellStars m n₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rcases shellStars_norm_bounds hm hp1 with ⟨hn1, hlo1, hhi1⟩
  rcases shellStars_norm_bounds hm hp2 with ⟨hn2, hlo2, hhi2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : starR n₁ + starW n₁ < starR n₂ := by
      have hle : starR (n₁ + 1) ≤ starR n₂ := starR_mono hlt
      rw [starR_succ] at hle
      linarith [starW_le_starR n₁, starR_pos n₁]
    linarith
  · have hstep : starR n₂ + starW n₂ < starR n₁ := by
      have hle : starR (n₂ + 1) ≤ starR n₁ := starR_mono hgt
      rw [starR_succ] at hle
      linarith [starW_le_starR n₂, starR_pos n₂]
    linarith

lemma shellStars_sep {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) {p q : Pt3}
    (hp : p ∈ shellStars m n) (hq : q ∈ shellStars m n) (hne : p ≠ q) :
    starH m n ≤ dist3 p q := by
  rcases (mem_shellStars_iff hm hn p).mp hp with ⟨k₁, rfl, _, _⟩
  rcases (mem_shellStars_iff hm hn q).mp hq with ⟨k₂, rfl, _, _⟩
  have hkne : k₁ ≠ k₂ := fun h => hne (by rw [h])
  have hex : ∃ i : Fin 3, k₁ i ≠ k₂ i := by
    by_contra h; push Not at h; exact hkne (funext h)
  rcases hex with ⟨i, hi⟩
  have h1 : (1 : ℤ) ≤ |k₁ i - k₂ i| := Int.one_le_abs (sub_ne_zero.mpr hi)
  have h1r : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by exact_mod_cast h1
  have hh : 0 < starH m n := starH_pos hm n
  have hcoord : starH m n ≤ |latPt (starH m n) k₁ i - latPt (starH m n) k₂ i| := by
    simp only [latPt, ← sub_mul, abs_mul, abs_of_pos hh]
    nlinarith
  exact le_trans hcoord (abs_sub_le_dist3 _ _ i)

/-! ## 4. Discrete lattice counting and coordinate-projection bounds -/

lemma card_Icc_int_ge {u v : ℝ} (_huv : u ≤ v) :
    v - u - 1 ≤ ((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) := by
  rw [Int.card_Icc]
  by_cases h : ⌈u⌉ ≤ ⌊v⌋ + 1
  · have hnn : 0 ≤ ⌊v⌋ + 1 - ⌈u⌉ := by omega
    have hEq : ((⌊v⌋ + 1 - ⌈u⌉).toNat : ℝ) = (⌊v⌋ : ℝ) + 1 - (⌈u⌉ : ℝ) := by
      have : ((⌊v⌋ + 1 - ⌈u⌉).toNat : ℤ) = ⌊v⌋ + 1 - ⌈u⌉ := Int.toNat_of_nonneg hnn
      exact_mod_cast this
    rw [hEq]
    have h1 : v - 1 < (⌊v⌋ : ℝ) := Int.sub_one_lt_floor v
    have h2 : (⌈u⌉ : ℝ) < u + 1 := Int.ceil_lt_add_one u
    linarith
  · push Not at h
    have hlt : (⌊v⌋ : ℝ) + 1 < (⌈u⌉ : ℝ) := by exact_mod_cast h
    have h1 : v < (⌊v⌋ : ℝ) + 1 := Int.lt_floor_add_one v
    have h2 : (⌈u⌉ : ℝ) < u + 1 := Int.ceil_lt_add_one u
    have hnn : (0 : ℝ) ≤ ((⌊v⌋ + 1 - ⌈u⌉).toNat : ℝ) := Nat.cast_nonneg _
    linarith

lemma card_int_le_of_diam {S : Finset ℤ} {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, ((a - b : ℤ) : ℝ) ≤ D) :
    (S.card : ℝ) ≤ D + 1 := by
  by_cases hne : S.Nonempty
  · let a₀ := S.min' hne
    let b₀ := S.max' hne
    have hsub : S ⊆ Finset.Icc a₀ b₀ := fun z hz =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S z hz, Finset.le_max' S z hz⟩
    have hle : S.card ≤ (Finset.Icc a₀ b₀).card := Finset.card_le_card hsub
    have hcard : ((Finset.Icc a₀ b₀).card : ℝ) = ((b₀ - a₀ : ℤ) : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hab : a₀ ≤ b₀ := Finset.min'_le S b₀ (Finset.max'_mem S hne)
      have hnn : 0 ≤ b₀ + 1 - a₀ := by omega
      have : ((b₀ + 1 - a₀).toNat : ℤ) = b₀ + 1 - a₀ := Int.toNat_of_nonneg hnn
      have hr : ((b₀ + 1 - a₀).toNat : ℝ) = ((b₀ + 1 - a₀ : ℤ) : ℝ) := by exact_mod_cast this
      rw [hr]; push_cast; ring
    have hd : ((b₀ - a₀ : ℤ) : ℝ) ≤ D := hdiam b₀ (Finset.max'_mem S hne) a₀ (Finset.min'_mem S hne)
    have hleR : (S.card : ℝ) ≤ ((Finset.Icc a₀ b₀).card : ℝ) := by exact_mod_cast hle
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp; linarith

lemma card_cube_int_le {S : Finset (Fin 3 → ℤ)} {x : Pt3} {h D : ℝ}
    (hh : 0 < h) (hD : 0 ≤ D)
    (hmem : ∀ k ∈ S, ∀ i : Fin 3, |(k i : ℝ) * h - x i| ≤ D) :
    (S.card : ℝ) ≤ (2 * D / h + 1) ^ 3 := by
  let I : Fin 3 → Finset ℤ := fun i => Finset.Icc ⌈(x i - D) / h⌉ ⌊(x i + D) / h⌋
  have hsub : S ⊆ Fintype.piFinset I := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi := abs_le.mp (hmem k hk i)
    constructor
    · exact Int.ceil_le.mpr ((div_le_iff₀ hh).mpr (by linarith))
    · exact Int.le_floor.mpr ((le_div_iff₀ hh).mpr (by linarith))
  have hcard_le : (S.card : ℝ) ≤ ((Fintype.piFinset I).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_three] at hcard_le
  have hI : ∀ i : Fin 3, ((I i).card : ℝ) ≤ 2 * D / h + 1 := by
    intro i
    apply card_int_le_of_diam (div_nonneg (by linarith) hh.le)
    intro a ha b hb
    rw [Finset.mem_Icc] at ha hb
    have ha' : (a : ℝ) ≤ (x i + D) / h := le_trans (by exact_mod_cast ha.2) (Int.floor_le _)
    have hb' : (x i - D) / h ≤ (b : ℝ) := le_trans (Int.le_ceil _) (by exact_mod_cast hb.1)
    push_cast
    have : (x i + D) / h - (x i - D) / h = 2 * D / h := by ring
    linarith
  have h0 := hI 0; have h1 := hI 1; have h2 := hI 2
  have hn0 : 0 ≤ ((I 0).card : ℝ) := Nat.cast_nonneg _
  have hn1 : 0 ≤ ((I 1).card : ℝ) := Nat.cast_nonneg _
  have hn2 : 0 ≤ ((I 2).card : ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ 2 * D / h + 1 := by positivity
  calc (S.card : ℝ) ≤ ((I 0).card : ℝ) * ((I 1).card : ℝ) * ((I 2).card : ℝ) := hcard_le
    _ ≤ (2 * D / h + 1) * (2 * D / h + 1) * (2 * D / h + 1) := by
        nlinarith [mul_le_mul h0 h1 hn1 hp]
    _ = (2 * D / h + 1) ^ 3 := by ring

/-- Core coordinate-projection shell counting bound: if every `k ∈ S` lies in a spherical shell
`R ≤ ‖h·k‖ ≤ R + W` with `W ≤ R`, stays in the signed cone `c ≤ s * (k i₀) * h` (`s = ±1`, `c > 0`),
and stays within `D` of `x` on the other two coordinates `j ≠ i₀`, then
`S.card ≤ (2 * D / h + 1)^2 * (3 * R * W / (2 * c * h) + 1)`. -/
lemma card_shell_cone_le {S : Finset (Fin 3 → ℤ)} {x : Pt3} {h R W c D s : ℝ} {i₀ : Fin 3}
    (hh : 0 < h) (hR : 0 < R) (hW : 0 < W) (hWR : W ≤ R) (hc : 0 < c) (hD : 0 ≤ D)
    (hs : s = 1 ∨ s = -1)
    (hshell : ∀ k ∈ S, R ≤ norm3 (latPt h k) ∧ norm3 (latPt h k) ≤ R + W)
    (hcone : ∀ k ∈ S, c ≤ s * ((k i₀ : ℝ) * h))
    (hbox : ∀ k ∈ S, ∀ j : Fin 3, j ≠ i₀ → |(k j : ℝ) * h - x j| ≤ D) :
    (S.card : ℝ) ≤ (2 * D / h + 1) ^ 2 * (3 * R * W / (2 * c * h) + 1) := by
  -- Pick the two complementary coordinate indices j₁, j₂ of i₀
  let j₁ : Fin 3 := ⟨(i₀.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let j₂ : Fin 3 := ⟨(i₀.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  have hj1 : j₁ ≠ i₀ := by fin_cases i₀ <;> decide
  have hj2 : j₂ ≠ i₀ := by fin_cases i₀ <;> decide
  have hj12 : j₁ ≠ j₂ := by fin_cases i₀ <;> decide
  -- Every pair (k j₁, k j₂) falls in the 2D integer box I₁ ×ˢ I₂
  let I₁ : Finset ℤ := Finset.Icc ⌈(x j₁ - D) / h⌉ ⌊(x j₁ + D) / h⌋
  let I₂ : Finset ℤ := Finset.Icc ⌈(x j₂ - D) / h⌉ ⌊(x j₂ + D) / h⌋
  let proj : (Fin 3 → ℤ) → ℤ × ℤ := fun k => (k j₁, k j₂)
  have himg : S.image proj ⊆ I₁ ×ˢ I₂ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have h1 := abs_le.mp (hbox k hk j₁ hj1)
    have h2 := abs_le.mp (hbox k hk j₂ hj2)
    refine ⟨⟨Int.ceil_le.mpr ((div_le_iff₀ hh).mpr (by linarith)),
             Int.le_floor.mpr ((le_div_iff₀ hh).mpr (by linarith))⟩,
            ⟨Int.ceil_le.mpr ((div_le_iff₀ hh).mpr (by linarith)),
             Int.le_floor.mpr ((le_div_iff₀ hh).mpr (by linarith))⟩⟩
  -- For each fixed fiber (a, b), the third coordinate k i₀ varies over an interval of length ≤ 3RW/(2ch)
  have hfiber : ∀ q ∈ I₁ ×ˢ I₂,
      ((S.filter fun k => proj k = q).card : ℝ) ≤ 3 * R * W / (2 * c * h) + 1 := by
    intro q _
    let F := S.filter fun k => proj k = q
    have hinj : Set.InjOn (fun k : Fin 3 → ℤ => k i₀) (F : Set (Fin 3 → ℤ)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hf1 := (Finset.mem_filter.mp hk₁).2
      have hf2 := (Finset.mem_filter.mp hk₂).2
      have hp12 : proj k₁ = proj k₂ := hf1.trans hf2.symm
      have h1 : k₁ j₁ = k₂ j₁ := congr_arg Prod.fst hp12
      have h2 : k₁ j₂ = k₂ j₂ := congr_arg Prod.snd hp12
      ext j
      fin_cases i₀ <;> fin_cases j <;> first | exact heq | exact h1 | exact h2
    have hcard_eq : F.card = (F.image fun k => k i₀).card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    apply card_int_le_of_diam (by positivity)
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨k₂, hk₂, rfl⟩
    have hS1 := (Finset.mem_filter.mp hk₁).1
    have hS2 := (Finset.mem_filter.mp hk₂).1
    have hp12 : proj k₁ = proj k₂ := (Finset.mem_filter.mp hk₁).2.trans (Finset.mem_filter.mp hk₂).2.symm
    have hj1eq : k₁ j₁ = k₂ j₁ := congr_arg Prod.fst hp12
    have hj2eq : k₁ j₂ = k₂ j₂ := congr_arg Prod.snd hp12
    -- Difference of squares of coordinate i₀ equals difference of norm3^2
    have hnorm_diff : ((k₁ i₀ : ℝ) * h) ^ 2 - ((k₂ i₀ : ℝ) * h) ^ 2 =
        norm3 (latPt h k₁) ^ 2 - norm3 (latPt h k₂) ^ 2 := by
      rw [norm3_sq_expand, norm3_sq_expand]
      simp only [latPt]
      fin_cases i₀
      · have e1 : k₁ 1 = k₂ 1 := hj1eq
        have e2 : k₁ 2 = k₂ 2 := hj2eq
        change ((k₁ 0 : ℝ) * h) ^ 2 - ((k₂ 0 : ℝ) * h) ^ 2 = _
        rw [e1, e2]; ring
      · have e1 : k₁ 2 = k₂ 2 := hj1eq
        have e2 : k₁ 0 = k₂ 0 := hj2eq
        change ((k₁ 1 : ℝ) * h) ^ 2 - ((k₂ 1 : ℝ) * h) ^ 2 = _
        rw [e1, e2]; ring
      · have e1 : k₁ 0 = k₂ 0 := hj1eq
        have e2 : k₁ 1 = k₂ 1 := hj2eq
        change ((k₁ 2 : ℝ) * h) ^ 2 - ((k₂ 2 : ℝ) * h) ^ 2 = _
        rw [e1, e2]; ring
    have hsh1 := hshell k₁ hS1
    have hsh2 := hshell k₂ hS2
    have hdiff_abs : |((k₁ i₀ : ℝ) * h) ^ 2 - ((k₂ i₀ : ℝ) * h) ^ 2| ≤ 3 * R * W := by
      rw [hnorm_diff, abs_le]
      have hsq1_lo : R ^ 2 ≤ norm3 (latPt h k₁) ^ 2 := by nlinarith [norm3_nonneg (latPt h k₁)]
      have hsq1_hi : norm3 (latPt h k₁) ^ 2 ≤ (R + W) ^ 2 := by nlinarith [norm3_nonneg (latPt h k₁)]
      have hsq2_lo : R ^ 2 ≤ norm3 (latPt h k₂) ^ 2 := by nlinarith [norm3_nonneg (latPt h k₂)]
      have hsq2_hi : norm3 (latPt h k₂) ^ 2 ≤ (R + W) ^ 2 := by nlinarith [norm3_nonneg (latPt h k₂)]
      constructor <;> nlinarith
    have hc1 := hcone k₁ hS1
    have hc2 := hcone k₂ hS2
    have hsum_ge : 2 * c ≤ |(k₁ i₀ : ℝ) * h + (k₂ i₀ : ℝ) * h| := by
      rcases hs with rfl | rfl
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    have hfac : |(k₁ i₀ : ℝ) * h - (k₂ i₀ : ℝ) * h| * |(k₁ i₀ : ℝ) * h + (k₂ i₀ : ℝ) * h|
        ≤ 3 * R * W := by
      rw [← abs_mul]
      have : ((k₁ i₀ : ℝ) * h - (k₂ i₀ : ℝ) * h) * ((k₁ i₀ : ℝ) * h + (k₂ i₀ : ℝ) * h) =
          ((k₁ i₀ : ℝ) * h) ^ 2 - ((k₂ i₀ : ℝ) * h) ^ 2 := by ring
      rwa [this]
    have hsub_le : |(k₁ i₀ : ℝ) - (k₂ i₀ : ℝ)| * h * (2 * c) ≤ 3 * R * W := by
      have hmul : |(k₁ i₀ : ℝ) - (k₂ i₀ : ℝ)| * h = |(k₁ i₀ : ℝ) * h - (k₂ i₀ : ℝ) * h| := by
        calc |(k₁ i₀ : ℝ) - (k₂ i₀ : ℝ)| * h
            = |(k₁ i₀ : ℝ) - (k₂ i₀ : ℝ)| * |h| := by rw [abs_of_pos hh]
          _ = |((k₁ i₀ : ℝ) - (k₂ i₀ : ℝ)) * h| := (abs_mul _ _).symm
          _ = |(k₁ i₀ : ℝ) * h - (k₂ i₀ : ℝ) * h| := by congr 1; ring
      rw [hmul]
      exact le_trans (mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)) hfac
    have hle1 : ((k₁ i₀ - k₂ i₀ : ℤ) : ℝ) ≤ |(k₁ i₀ : ℝ) - (k₂ i₀ : ℝ)| := by
      push_cast; exact le_abs_self _
    have hle2 : |(k₁ i₀ : ℝ) - (k₂ i₀ : ℝ)| ≤ 3 * R * W / (2 * c * h) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact le_trans hle1 hle2
  -- Sum over fibers in I₁ ×ˢ I₂
  have hpart : S.card = ∑ q ∈ I₁ ×ˢ I₂, (S.filter fun k => proj k = q).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hk
        exact ⟨proj k, himg (Finset.mem_image_of_mem proj hk), hk, rfl⟩
      · rintro ⟨_, _, hk, _⟩; exact hk
    · intro q₁ _ q₂ _ hne
      exact Finset.disjoint_left.mpr fun k hk1 hk2 =>
        hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hsum_le : (S.card : ℝ) ≤ ((I₁ ×ˢ I₂).card : ℝ) * (3 * R * W / (2 * c * h) + 1) := by
    rw [hpart, Nat.cast_sum]
    calc ∑ q ∈ I₁ ×ˢ I₂, ((S.filter fun k => proj k = q).card : ℝ)
        ≤ ∑ _q ∈ I₁ ×ˢ I₂, (3 * R * W / (2 * c * h) + 1) :=
          Finset.sum_le_sum fun q hq => hfiber q hq
      _ = ((I₁ ×ˢ I₂).card : ℝ) * (3 * R * W / (2 * c * h) + 1) := by
          simp; ring
  have hI1 : (I₁.card : ℝ) ≤ 2 * D / h + 1 := by
    apply card_int_le_of_diam (by positivity)
    intro a ha b hb
    rw [Finset.mem_Icc] at ha hb
    have ha' : (a : ℝ) ≤ (x j₁ + D) / h := le_trans (by exact_mod_cast ha.2) (Int.floor_le _)
    have hb' : (x j₁ - D) / h ≤ (b : ℝ) := le_trans (Int.le_ceil _) (by exact_mod_cast hb.1)
    have hlen : (x j₁ + D) / h - (x j₁ - D) / h = 2 * D / h := by ring
    push_cast
    linarith
  have hI2 : (I₂.card : ℝ) ≤ 2 * D / h + 1 := by
    apply card_int_le_of_diam (by positivity)
    intro a ha b hb
    rw [Finset.mem_Icc] at ha hb
    have ha' : (a : ℝ) ≤ (x j₂ + D) / h := le_trans (by exact_mod_cast ha.2) (Int.floor_le _)
    have hb' : (x j₂ - D) / h ≤ (b : ℝ) := le_trans (Int.le_ceil _) (by exact_mod_cast hb.1)
    have hlen : (x j₂ + D) / h - (x j₂ - D) / h = 2 * D / h := by ring
    push_cast
    linarith
  have hprod_le : ((I₁ ×ˢ I₂).card : ℝ) ≤ (2 * D / h + 1) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul]
    have hnn1 : 0 ≤ (I₁.card : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ (I₂.card : ℝ) := Nat.cast_nonneg _
    have hp : 0 ≤ 2 * D / h + 1 := by positivity
    nlinarith [mul_le_mul hI1 hI2 hnn2 hp]
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right hprod_le (by positivity))

/-- Upper bound on the total number of stars in shell `n` (union over 6 signed coordinate cones). -/
lemma shellStars_card_le {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (hhW : starH m n ≤ starW n) :
    ((shellStars m n).card : ℝ) ≤ 600 * starW n / m := by
  rw [shellStars_card_eq_idx hm n]
  let h := starH m n
  let R := starR n
  let W := starW n
  have hh : 0 < h := starH_pos hm n
  have hR : 0 < R := starR_pos n
  have hW : 0 < W := starW_pos n
  have hWR : W ≤ R := starW_le_starR n
  have hcone_bound : ∀ (i₀ : Fin 3) (s : ℝ), s = 1 ∨ s = -1 →
      (((shellIdx m n).filter fun k => R / 2 ≤ s * ((k i₀ : ℝ) * h)).card : ℝ)
        ≤ 100 * W / m := by
    intro i₀ s hs
    have hle := card_shell_cone_le (S := (shellIdx m n).filter fun k => R / 2 ≤ s * ((k i₀ : ℝ) * h))
      (x := 0) (h := h) (R := R) (W := W) (c := R / 2) (D := 2 * R) (s := s) (i₀ := i₀)
      hh hR hW hWR (by linarith) (by linarith) hs
      (fun k hk => (mem_shellIdx_iff hm hn k).mp (Finset.mem_filter.mp hk).1)
      (fun k hk => (Finset.mem_filter.mp hk).2)
      (fun k hk j _ => by
        have hsh := (mem_shellIdx_iff hm hn k).mp (Finset.mem_filter.mp hk).1
        have h1 : |(k j : ℝ) * h| ≤ norm3 (latPt h k) := abs_le_norm3 (latPt h k) j
        simpa using le_trans h1 (by linarith [hsh.2, hWR]))
    have h1 : 2 * (2 * R) / h + 1 ≤ 5 * R / h := by
      have hhR : h ≤ R := le_trans hhW hWR
      rw [div_add_one hh.ne', div_le_div_iff_of_pos_right hh]; linarith
    have h2 : 3 * R * W / (2 * (R / 2) * h) + 1 ≤ 4 * W / h := by
      have hsimp : 3 * R * W / (2 * (R / 2) * h) = 3 * W / h := by field_simp
      rw [hsimp, div_add_one hh.ne', div_le_div_iff_of_pos_right hh]; linarith
    have hprod : (2 * (2 * R) / h + 1) ^ 2 * (3 * R * W / (2 * (R / 2) * h) + 1)
        ≤ (5 * R / h) ^ 2 * (4 * W / h) := by
      have hp1 : 0 ≤ 2 * (2 * R) / h + 1 := by positivity
      have hp2 : 0 ≤ 3 * R * W / (2 * (R / 2) * h) + 1 := by positivity
      have hsq : (2 * (2 * R) / h + 1) ^ 2 ≤ (5 * R / h) ^ 2 := by nlinarith
      exact mul_le_mul hsq h2 hp2 (by positivity)
    have hident : (5 * R / h) ^ 2 * (4 * W / h) = 100 * W / m := by
      have hcube : h ^ 3 = m * R ^ 2 := starH_cube hm n
      have hne : h ≠ 0 := hh.ne'
      have hne3 : h ^ 3 ≠ 0 := pow_ne_zero 3 hne
      calc (5 * R / h) ^ 2 * (4 * W / h)
          = 100 * R ^ 2 * W / h ^ 3 := by ring
        _ = 100 * R ^ 2 * W / (m * R ^ 2) := by rw [hcube]
        _ = 100 * W / m := by field_simp
    exact le_trans hle (hident ▸ hprod)
  -- Cover shellIdx m n by the 6 cones (i₀ ∈ Fin 3, s ∈ {1, -1})
  let Cpos (i₀ : Fin 3) := (shellIdx m n).filter fun k => R / 2 ≤ 1 * ((k i₀ : ℝ) * h)
  let Cneg (i₀ : Fin 3) := (shellIdx m n).filter fun k => R / 2 ≤ (-1) * ((k i₀ : ℝ) * h)
  have hcov : shellIdx m n ⊆ (Finset.univ.biUnion Cpos) ∪ (Finset.univ.biUnion Cneg) := by
    intro k hk
    have hsh := (mem_shellIdx_iff hm hn k).mp hk
    rcases exists_coord_ge_half_norm3 (latPt h k) with ⟨i₀, hi₀⟩
    have habs : R / 2 ≤ |(k i₀ : ℝ) * h| := le_trans (by linarith [hsh.1]) hi₀
    rw [Finset.mem_union]
    rcases le_total 0 ((k i₀ : ℝ) * h) with hnn | hnp
    · left
      rw [Finset.mem_biUnion]
      refine ⟨i₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hk, ?_⟩⟩
      rw [abs_of_nonneg hnn] at habs; linarith
    · right
      rw [Finset.mem_biUnion]
      refine ⟨i₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hk, ?_⟩⟩
      rw [abs_of_nonpos hnp] at habs; linarith
  have hcard : ((shellIdx m n).card : ℝ) ≤
      (∑ i₀ : Fin 3, ((Cpos i₀).card : ℝ)) + (∑ i₀ : Fin 3, ((Cneg i₀).card : ℝ)) := by
    have h1 : (shellIdx m n).card ≤
        (Finset.univ.biUnion Cpos).card + (Finset.univ.biUnion Cneg).card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    have h2 : (Finset.univ.biUnion Cpos).card ≤ ∑ i₀ : Fin 3, (Cpos i₀).card :=
      Finset.card_biUnion_le
    have h3 : (Finset.univ.biUnion Cneg).card ≤ ∑ i₀ : Fin 3, (Cneg i₀).card :=
      Finset.card_biUnion_le
    have htot : (shellIdx m n).card ≤
        (∑ i₀ : Fin 3, (Cpos i₀).card) + (∑ i₀ : Fin 3, (Cneg i₀).card) := by omega
    exact_mod_cast htot
  have hp : ∑ i₀ : Fin 3, ((Cpos i₀).card : ℝ) ≤ 300 * W / m := by
    calc ∑ i₀ : Fin 3, ((Cpos i₀).card : ℝ)
        ≤ ∑ _i₀ : Fin 3, (100 * W / m) := Finset.sum_le_sum fun i₀ _ => hcone_bound i₀ 1 (Or.inl rfl)
      _ = 300 * W / m := by simp; ring
  have hn' : ∑ i₀ : Fin 3, ((Cneg i₀).card : ℝ) ≤ 300 * W / m := by
    calc ∑ i₀ : Fin 3, ((Cneg i₀).card : ℝ)
        ≤ ∑ _i₀ : Fin 3, (100 * W / m) := Finset.sum_le_sum fun i₀ _ => hcone_bound i₀ (-1) (Or.inr rfl)
      _ = 300 * W / m := by simp; ring
  calc ((shellIdx m n).card : ℝ)
      ≤ (∑ i₀ : Fin 3, ((Cpos i₀).card : ℝ)) + (∑ i₀ : Fin 3, ((Cneg i₀).card : ℝ)) := hcard
    _ ≤ 300 * W / m + 300 * W / m := add_le_add hp hn'
    _ = 600 * W / m := by ring

/-- Total mass of shell `n` is at most `600 * starW n` once `starH m n ≤ starW n`. -/
lemma shellMass_le {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (hhW : starH m n ≤ starW n) :
    shellMass m n ≤ 600 * starW n := by
  unfold shellMass
  have h := shellStars_card_le hm hn hhW
  have := mul_le_mul_of_nonneg_left h hm.le
  rwa [mul_div_cancel₀ _ hm.ne'] at this

/-- For every `m > 0`, there is a uniform constant `C_m > 0` such that `shellMass m n ≤ C_m * starW n` for all `n`. -/
lemma exists_shellMass_const {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, shellMass m n ≤ C * starW n := by
  -- Pick N₁ so that starH m n ≤ starW n for all n ≥ N₁
  have hlim : Tendsto (fun n : ℕ => (4 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hlim (m ^ ((1 : ℝ) / 3))) with ⟨N₁, hN₁⟩
  -- For n ≥ max N₁ 1, starH m n ≤ starW n
  let N := max N₁ 1
  have hge : ∀ n : ℕ, N ≤ n → shellMass m n ≤ 600 * starW n := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have h4 : m ^ ((1 : ℝ) / 3) ≤ (4 : ℝ) ^ n := hN₁ n (le_trans (le_max_left _ _) hn)
    have hhW : starH m n ≤ starW n := by
      unfold starH starW
      have hpow : (2 : ℝ) ^ (12 * n) = (4 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) := by
        have h4eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        rw [h4eq, ← pow_add]; congr 1; ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    exact shellMass_le hm hn1 hhW
  let C := max 600 (∑ k ∈ Finset.range N, shellMass m k)
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 600) (le_max_left _ _), fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact le_trans (hge n hn) (mul_le_mul_of_nonneg_right (le_max_left _ _) (starW_pos n).le)
  · have hlt : n < N := Nat.lt_of_not_le hn
    have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hlt
    have hsingle : shellMass m n ≤ ∑ k ∈ Finset.range N, shellMass m k :=
      Finset.single_le_sum (fun k _ => by unfold shellMass; positivity) hmem
    have hW1 : (1 : ℝ) ≤ starW n := by
      unfold starW; exact one_le_pow₀ (by norm_num)
    have hCnn : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
    calc shellMass m n ≤ C := le_trans hsingle (le_max_right _ _)
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * starW n := mul_le_mul_of_nonneg_left hW1 hCnn

/-! ## 5. Averaging cubes: isolation from other shells, lower bound on `starA`, and decay on `starB` -/

/-- No star of another shell `k ≠ n` enters `cube3 x a` whenever `x` is in the middle half of shell `n`
and `a ≤ starR n / 16` (`n ≥ 1`). -/
lemma other_shell_not_mem_cube {m : ℝ} (hm : 0 < m) {n : ℕ} (_hn : 1 ≤ n) {x : Pt3} {a : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ starR n / 16)
    (hxlo : starR n + starW n / 4 ≤ norm3 x) (hxhi : norm3 x ≤ starR n + 3 * starW n / 4)
    {k : ℕ} (hk : k ≠ n) {p : Pt3} (hp : p ∈ shellStars m k) :
    p ∉ cube3 x a := by
  intro hpc
  have hd : dist3 p x ≤ a := dist3_le_of_cube ha0 hpc
  have habs := abs_le.mp (abs_norm3_sub_le_dist3 p x)
  rcases shellStars_norm_bounds hm hp with ⟨hk1, hplo, hphi⟩
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hsucc : starR (k + 1) ≤ starR n := starR_mono hlt
    rw [starR_succ] at hsucc
    have hprev : starR k + starW k ≤ starR n / 16384 := by
      linarith [starW_le_starR k, starR_pos k]
    linarith [starR_pos n, starW_pos n]
  · have hsucc : starR (n + 1) ≤ starR k := starR_mono hgt
    rw [starR_succ] at hsucc
    linarith [starW_le_starR n, starR_pos n]

/-- Exact lower bound on the number of stars in `cube3 x (starA n)` and its discrete mean density
(Clause (iv) of `EqStars143`). -/
lemma cubeA_lower_bounds {m : ℝ} (hm : 0 < m) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x : Pt3,
      starR n + starW n / 4 ≤ norm3 x → norm3 x ≤ starR n + 3 * starW n / 4 →
        (∀ k : ℕ, k ≠ n → ∀ p ∈ shellStars m k, p ∉ cube3 x (starA n))
        ∧ (starA n / starH m n - 1) ^ 3 ≤ ((cubeStars m n x (starA n)).card : ℝ)
        ∧ 1 / 2 ≤ cubeMean m n x (starA n) * norm3 x ^ 2 := by
  -- Pick N₁ so that 5 * m^(1/3) ≤ 2^n for all n ≥ N₁
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hlim (5 * m ^ ((1 : ℝ) / 3))) with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 3, fun n hn x hxlo hxhi => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have h5 : 5 * m ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ n := hN₁ n (le_trans (le_max_left _ _) hn)
  have hh : 0 < starH m n := starH_pos hm n
  have ha : 0 < starA n := starA_pos n
  have haW : starA n < starW n / 4 := starA_lt_quarter_starW hn3
  have haR : starA n ≤ starR n / 16 := by
    have : starA n / starR n = ((1 : ℝ) / 16) ^ n := starA_div_starR n
    have hpow : ((1 : ℝ) / 16) ^ n ≤ (1 : ℝ) / 16 := by
      calc ((1 : ℝ) / 16) ^ n ≤ ((1 : ℝ) / 16) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hn1
        _ = 1 / 16 := pow_one _
    rw [← this, div_le_iff₀ (starR_pos n)] at hpow
    linarith
  refine ⟨fun k hk p hp => other_shell_not_mem_cube hm hn1 ha.le haR hxlo hxhi hk hp, ?_, ?_⟩
  · -- Lower bound on (cubeStars m n x (starA n)).card
    let I : Fin 3 → Finset ℤ := fun i =>
      Finset.Icc ⌈(x i - starA n / 2) / starH m n⌉ ⌊(x i + starA n / 2) / starH m n⌋
    let L : Finset (Fin 3 → ℤ) := Fintype.piFinset I
    have hmap : L.image (latPt (starH m n)) ⊆ cubeStars m n x (starA n) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      rw [Fintype.mem_piFinset] at hk
      have hpc : latPt (starH m n) k ∈ cube3 x (starA n) := by
        intro i
        have hi := Finset.mem_Icc.mp (hk i)
        have hlo : (x i - starA n / 2) / starH m n ≤ (k i : ℝ) :=
          le_trans (Int.le_ceil _) (by exact_mod_cast hi.1)
        have hhi : (k i : ℝ) ≤ (x i + starA n / 2) / starH m n :=
          le_trans (by exact_mod_cast hi.2) (Int.floor_le _)
        have hlo' : x i - starA n / 2 ≤ (k i : ℝ) * starH m n := (div_le_iff₀ hh).mp hlo
        have hhi' : (k i : ℝ) * starH m n ≤ x i + starA n / 2 := (le_div_iff₀ hh).mp hhi
        rw [abs_le]; simp only [latPt]; constructor <;> linarith
      have hd : dist3 (latPt (starH m n) k) x ≤ starA n := dist3_le_of_cube ha.le hpc
      have hnorm := abs_le.mp (abs_norm3_sub_le_dist3 (latPt (starH m n) k) x)
      have hmem : latPt (starH m n) k ∈ shellStars m n :=
        (mem_shellStars_iff hm hn1 _).mpr ⟨k, rfl, by linarith, by linarith⟩
      exact Finset.mem_filter.mpr ⟨hmem, hpc⟩
    have hcard_le : (L.card : ℝ) ≤ ((cubeStars m n x (starA n)).card : ℝ) := by
      have h1 := Finset.card_le_card hmap
      rw [Finset.card_image_of_injective _ (latPt_injective hh)] at h1
      exact_mod_cast h1
    have hratio : 5 ≤ starA n / starH m n := by
      rw [starA_div_starH hm n, le_div_iff₀ (Real.rpow_pos_of_pos hm _)]
      exact h5
    have hI : ∀ i : Fin 3, starA n / starH m n - 1 ≤ ((I i).card : ℝ) := by
      intro i
      have huv : (x i - starA n / 2) / starH m n ≤ (x i + starA n / 2) / starH m n :=
        div_le_div_of_nonneg_right (by linarith) hh.le
      have := card_Icc_int_ge huv
      have hlen : (x i + starA n / 2) / starH m n - (x i - starA n / 2) / starH m n =
          starA n / starH m n := by ring
      linarith
    have hL : (starA n / starH m n - 1) ^ 3 ≤ (L.card : ℝ) := by
      rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_three]
      have h0 := hI 0; have h1 := hI 1; have h2 := hI 2
      have hp : 0 ≤ starA n / starH m n - 1 := by linarith
      have h01 : (starA n / starH m n - 1) ^ 2 ≤ ((I 0).card : ℝ) * ((I 1).card : ℝ) := by
        nlinarith [mul_le_mul h0 h1 hp (le_trans hp h0)]
      calc (starA n / starH m n - 1) ^ 3
          = (starA n / starH m n - 1) ^ 2 * (starA n / starH m n - 1) := by ring
        _ ≤ ((I 0).card : ℝ) * ((I 1).card : ℝ) * ((I 2).card : ℝ) :=
            mul_le_mul h01 h2 hp (by positivity)
    exact le_trans hL hcard_le
  · -- Lower bound on cubeMean * norm3 x ^ 2 ≥ 1/2
    -- Repeat the card lower bound cleanly via cubeStars
    let I : Fin 3 → Finset ℤ := fun i =>
      Finset.Icc ⌈(x i - starA n / 2) / starH m n⌉ ⌊(x i + starA n / 2) / starH m n⌋
    let L : Finset (Fin 3 → ℤ) := Fintype.piFinset I
    have hmap : L.image (latPt (starH m n)) ⊆ cubeStars m n x (starA n) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      rw [Fintype.mem_piFinset] at hk
      have hpc : latPt (starH m n) k ∈ cube3 x (starA n) := by
        intro i
        have hi := Finset.mem_Icc.mp (hk i)
        have hlo' : x i - starA n / 2 ≤ (k i : ℝ) * starH m n :=
          (div_le_iff₀ hh).mp (le_trans (Int.le_ceil _) (by exact_mod_cast hi.1))
        have hhi' : (k i : ℝ) * starH m n ≤ x i + starA n / 2 :=
          (le_div_iff₀ hh).mp (le_trans (by exact_mod_cast hi.2) (Int.floor_le _))
        rw [abs_le]; simp only [latPt]; constructor <;> linarith
      have hd : dist3 (latPt (starH m n) k) x ≤ starA n := dist3_le_of_cube ha.le hpc
      have hnorm := abs_le.mp (abs_norm3_sub_le_dist3 (latPt (starH m n) k) x)
      exact Finset.mem_filter.mpr
        ⟨(mem_shellStars_iff hm hn1 _).mpr ⟨k, rfl, by linarith, by linarith⟩, hpc⟩
    have hratio : 5 ≤ starA n / starH m n := by
      rw [starA_div_starH hm n, le_div_iff₀ (Real.rpow_pos_of_pos hm _)]
      exact h5
    have hcard : (starA n / starH m n - 1) ^ 3 ≤ ((cubeStars m n x (starA n)).card : ℝ) := by
      have hcard_le : (L.card : ℝ) ≤ ((cubeStars m n x (starA n)).card : ℝ) := by
        have h1 := Finset.card_le_card hmap
        rw [Finset.card_image_of_injective _ (latPt_injective hh)] at h1
        exact_mod_cast h1
      have hI : ∀ i : Fin 3, starA n / starH m n - 1 ≤ ((I i).card : ℝ) := by
        intro i
        have := card_Icc_int_ge (div_le_div_of_nonneg_right (by linarith : x i - starA n / 2 ≤ x i + starA n / 2) hh.le)
        have hlen : (x i + starA n / 2) / starH m n - (x i - starA n / 2) / starH m n =
            starA n / starH m n := by ring
        linarith
      rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_three] at hcard_le
      have hp : 0 ≤ starA n / starH m n - 1 := by linarith
      have h0 := hI 0; have h1 := hI 1; have h2 := hI 2
      have h01 : (starA n / starH m n - 1) ^ 2 ≤ ((I 0).card : ℝ) * ((I 1).card : ℝ) := by
        nlinarith [mul_le_mul h0 h1 hp (le_trans hp h0)]
      exact le_trans (by
        calc (starA n / starH m n - 1) ^ 3
            = (starA n / starH m n - 1) ^ 2 * (starA n / starH m n - 1) := by ring
          _ ≤ ((I 0).card : ℝ) * ((I 1).card : ℝ) * ((I 2).card : ℝ) :=
              mul_le_mul h01 h2 hp (by positivity)) hcard_le
    -- From hratio ≥ 5, (1 - h/a)^3 ≥ (4/5)^3 = 64/125 ≥ 1/2
    have hha : starH m n / starA n ≤ 1 / 5 := by
      rw [div_le_div_iff₀ ha (by norm_num : (0 : ℝ) < 5)]
      rw [le_div_iff₀ hh] at hratio
      linarith
    have h45 : (4 : ℝ) / 5 ≤ 1 - starH m n / starA n := by linarith
    have hcube45 : (1 : ℝ) / 2 ≤ (1 - starH m n / starA n) ^ 3 := by
      have : ((4 : ℝ) / 5) ^ 3 ≤ (1 - starH m n / starA n) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) h45 3
      linarith [show ((4 : ℝ) / 5) ^ 3 = 64 / 125 by norm_num]
    have hstep1 : (1 - starH m n / starA n) ^ 3 ≤ cubeMean m n x (starA n) * starR n ^ 2 := by
      unfold cubeMean
      have hrew : (1 - starH m n / starA n) ^ 3 =
          m * (starA n / starH m n - 1) ^ 3 / starA n ^ 3 * starR n ^ 2 := by
        have hc := starH_cube hm n
        have ha_ne : starA n ≠ 0 := ha.ne'
        have hh_ne : starH m n ≠ 0 := hh.ne'
        have hR_ne : starR n ≠ 0 := (starR_pos n).ne'
        have hm_ne : m ≠ 0 := hm.ne'
        have hmul : (1 - starH m n / starA n) ^ 3 * (starA n ^ 3 * starH m n ^ 3) =
            (starA n / starH m n - 1) ^ 3 * starH m n ^ 3 * starH m n ^ 3 := by
          field_simp
        have hdiv : (1 - starH m n / starA n) ^ 3 =
            (starA n / starH m n - 1) ^ 3 * starH m n ^ 3 / starA n ^ 3 := by
          field_simp
        rw [hdiv, hc]; ring
      rw [hrew]
      have hmul : m * (starA n / starH m n - 1) ^ 3 ≤ m * ((cubeStars m n x (starA n)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard hm.le
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hmul (by positivity)) (sq_nonneg _)
    have hxsq : starR n ^ 2 ≤ norm3 x ^ 2 := by
      have : starR n ≤ norm3 x := by linarith [starW_pos n]
      nlinarith [starR_pos n, norm3_nonneg x]
    have hmean_nn : 0 ≤ cubeMean m n x (starA n) := by unfold cubeMean; positivity
    exact le_trans hcube45 (le_trans hstep1 (mul_le_mul_of_nonneg_left hxsq hmean_nn))

/-- Wide-cube scale sensitivity (Clause (v)): over cubes of side `starB n = 2^(14n)`,
`cubeMean m n (x n) (starB n) * norm3 (x n)^2 → 0`. -/
lemma cubeB_mean_tendsto_zero {m : ℝ} (hm : 0 < m) (x : ℕ → Pt3)
    (hx : ∀ n : ℕ, starR n + starW n / 4 ≤ norm3 (x n) ∧ norm3 (x n) ≤ starR n + 3 * starW n / 4) :
    Tendsto (fun n => cubeMean m n (x n) (starB n) * norm3 (x n) ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (4 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hlim (m ^ ((1 : ℝ) / 3))) with ⟨N₁, hN₁⟩
  -- Bound cubeMean * norm3^2 ≤ 120 * (1/4)^n for all n ≥ max N₁ 4
  have hbound : ∀ n : ℕ, max N₁ 4 ≤ n →
      cubeMean m n (x n) (starB n) * norm3 (x n) ^ 2 ≤ 120 * ((1 : ℝ) / 4) ^ n := by
    intro n hn
    have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : 1 ≤ n := by omega
    have h4 : m ^ ((1 : ℝ) / 3) ≤ (4 : ℝ) ^ n := hN₁ n (le_trans (le_max_left _ _) hn)
    let h := starH m n
    let R := starR n
    let W := starW n
    let B := starB n
    have hh : 0 < h := starH_pos hm n
    have hR : 0 < R := starR_pos n
    have hW : 0 < W := starW_pos n
    have hB : 0 < B := starB_pos n
    have hWR : W ≤ R := starW_le_starR n
    have hhW : h ≤ W := by
      show starH m n ≤ starW n
      unfold starH starW
      have hpow : (2 : ℝ) ^ (12 * n) = (4 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) := by
        have h4eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        rw [h4eq, ← pow_add]; congr 1; ring
      rw [hpow]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have hWB : W ≤ B := by
      show starW n ≤ starB n; unfold starW starB
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hBR : B ≤ R / 16 := starB_le_eighth_starR hn4
    -- Choose the largest coordinate i₀ of x n: |x n i₀| ≥ R / 2
    rcases exists_coord_ge_half_norm3 (x n) with ⟨i₀, hi₀⟩
    have hiR : R / 2 ≤ |x n i₀| := le_trans (by linarith [(hx n).1, hW]) hi₀
    let s : ℝ := if 0 ≤ x n i₀ then 1 else -1
    have hs : s = 1 ∨ s = -1 := by by_cases h0 : 0 ≤ x n i₀ <;> simp [s, h0]
    have hxs : R / 2 ≤ s * x n i₀ := by
      by_cases h0 : 0 ≤ x n i₀
      · simp only [s, h0, ↓reduceIte, one_mul]; rwa [abs_of_nonneg h0] at hiR
      · simp only [s, h0, ↓reduceIte]; rw [abs_of_neg (lt_of_not_ge h0)] at hiR; linarith
    -- Pull back cubeStars to an index finset S ⊆ shellIdx m n
    let S : Finset (Fin 3 → ℤ) :=
      (shellIdx m n).filter fun k => ∀ i : Fin 3, |(k i : ℝ) * h - x n i| ≤ B / 2
    have hcard_eq : (cubeStars m n (x n) B).card = S.card := by
      have himg : cubeStars m n (x n) B = S.image (latPt h) := by
        ext p
        simp only [cubeStars, S, shellStars, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hc⟩; exact ⟨k, ⟨hk, hc⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hc⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hc⟩
      rw [himg, Finset.card_image_of_injective _ (latPt_injective hh)]
    have hScard := card_shell_cone_le (S := S) (x := x n) (h := h) (R := R) (W := W)
      (c := R / 4) (D := B / 2) (s := s) (i₀ := i₀)
      hh hR hW hWR (by linarith) (by linarith) hs
      (fun k hk => (mem_shellIdx_iff hm hn1 k).mp (Finset.mem_filter.mp hk).1)
      (fun k hk => by
        have hbox0 := abs_le.mp ((Finset.mem_filter.mp hk).2 i₀)
        rcases hs with h1 | h1 <;> rw [h1] at hxs ⊢ <;> linarith)
      (fun k hk j _ => (Finset.mem_filter.mp hk).2 j)
    have h1 : 2 * (B / 2) / h + 1 ≤ 2 * B / h := by
      have hhB : h ≤ B := le_trans hhW hWB
      have : 2 * (B / 2) / h = B / h := by ring
      rw [this, div_add_one hh.ne', div_le_div_iff_of_pos_right hh]; linarith
    have h2 : 3 * R * W / (2 * (R / 4) * h) + 1 ≤ 7 * W / h := by
      have hsimp : 3 * R * W / (2 * (R / 4) * h) = 6 * W / h := by field_simp; ring
      rw [hsimp, div_add_one hh.ne', div_le_div_iff_of_pos_right hh]; linarith
    have hcard_bound : (S.card : ℝ) ≤ 28 * B ^ 2 * W / (m * R ^ 2) := by
      have hsq : (2 * (B / 2) / h + 1) ^ 2 ≤ (2 * B / h) ^ 2 := by
        have : 0 ≤ 2 * (B / 2) / h + 1 := by positivity
        nlinarith
      have hprod : (2 * (B / 2) / h + 1) ^ 2 * (3 * R * W / (2 * (R / 4) * h) + 1)
          ≤ (2 * B / h) ^ 2 * (7 * W / h) :=
        mul_le_mul hsq h2 (by positivity) (by positivity)
      have hident : (2 * B / h) ^ 2 * (7 * W / h) = 28 * B ^ 2 * W / (m * R ^ 2) := by
        have hc : h ^ 3 = m * R ^ 2 := starH_cube hm n
        calc (2 * B / h) ^ 2 * (7 * W / h) = 28 * B ^ 2 * W / h ^ 3 := by ring
          _ = 28 * B ^ 2 * W / (m * R ^ 2) := by rw [hc]
      exact le_trans hScard (hident ▸ hprod)
    have hxhi : norm3 (x n) ^ 2 ≤ 4 * R ^ 2 := by
      have : norm3 (x n) ≤ 2 * R := by linarith [(hx n).2, hWR]
      nlinarith [norm3_nonneg (x n)]
    have hWdivB : W / B = ((1 : ℝ) / 4) ^ n := by
      show starW n / starB n = ((1 : ℝ) / 4) ^ n
      unfold starW starB
      have ha' : (2 : ℝ) ^ (12 * n) = ((2 : ℝ) ^ 12) ^ n := by rw [← pow_mul]
      have hb' : (2 : ℝ) ^ (14 * n) = ((2 : ℝ) ^ 14) ^ n := by rw [← pow_mul]
      rw [ha', hb', ← div_pow]; congr 1; norm_num
    unfold cubeMean
    rw [hcard_eq]
    have hmean_le : m * (S.card : ℝ) / B ^ 3 ≤ 28 * W / (B * R ^ 2) := by
      have hmS : m * (S.card : ℝ) ≤ 28 * B ^ 2 * W / R ^ 2 := by
        have := mul_le_mul_of_nonneg_left hcard_bound hm.le
        calc m * (S.card : ℝ) ≤ m * (28 * B ^ 2 * W / (m * R ^ 2)) := this
          _ = 28 * B ^ 2 * W / R ^ 2 := by field_simp
      calc m * (S.card : ℝ) / B ^ 3
          ≤ (28 * B ^ 2 * W / R ^ 2) / B ^ 3 := div_le_div_of_nonneg_right hmS (by positivity)
        _ = 28 * W / (B * R ^ 2) := by field_simp
    calc m * (S.card : ℝ) / B ^ 3 * norm3 (x n) ^ 2
        ≤ (28 * W / (B * R ^ 2)) * (4 * R ^ 2) :=
          mul_le_mul hmean_le hxhi (sq_nonneg _) (by positivity)
      _ = 112 * (W / B) := by field_simp; ring
      _ = 112 * ((1 : ℝ) / 4) ^ n := by rw [hWdivB]
      _ ≤ 120 * ((1 : ℝ) / 4) ^ n := by
          have : 0 ≤ ((1 : ℝ) / 4) ^ n := by positivity
          linarith
  have hzero : Tendsto (fun n : ℕ => 120 * ((1 : ℝ) / 4) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul 120
    simpa using this
  exact squeeze_zero' (Eventually.of_forall fun n => by
    unfold cubeMean
    exact mul_nonneg (div_nonneg (mul_nonneg hm.le (Nat.cast_nonneg _)) (pow_nonneg (starB_pos n).le 3))
      (sq_nonneg _))
    (Filter.eventually_atTop.mpr ⟨max N₁ 4, hbound⟩) hzero

/-! ## 6. Cumulative mass and the radial Gauss potential -/

lemma starCumMass_nonneg {m : ℝ} (hm : 0 < m) (r : ℝ) : 0 ≤ starCumMass m r := by
  unfold starCumMass
  exact Finset.sum_nonneg fun _ _ => mul_nonneg hm.le (Nat.cast_nonneg _)

lemma starCumMass_mono {m : ℝ} (hm : 0 < m) : Monotone (starCumMass m) := by
  intro r₁ r₂ hr
  unfold starCumMass
  have hceil : Nat.ceil (max r₁ 0) + 1 ≤ Nat.ceil (max r₂ 0) + 1 :=
    Nat.add_le_add_right (Nat.ceil_mono (max_le_max_right 0 hr)) 1
  have hsub : Finset.range (Nat.ceil (max r₁ 0) + 1) ⊆ Finset.range (Nat.ceil (max r₂ 0) + 1) :=
    Finset.range_mono hceil
  calc ∑ n ∈ Finset.range (Nat.ceil (max r₁ 0) + 1),
          m * (((shellStars m n).filter fun p => norm3 p ≤ r₁).card : ℝ)
      ≤ ∑ n ∈ Finset.range (Nat.ceil (max r₁ 0) + 1),
          m * (((shellStars m n).filter fun p => norm3 p ≤ r₂).card : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        apply mul_le_mul_of_nonneg_left _ hm.le
        exact_mod_cast Finset.card_le_card (fun p hp => by
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, le_trans hp.2 hr⟩)
    _ ≤ ∑ n ∈ Finset.range (Nat.ceil (max r₂ 0) + 1),
          m * (((shellStars m n).filter fun p => norm3 p ≤ r₂).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg hm.le (Nat.cast_nonneg _)

lemma shellMass_le_starCumMass {m : ℝ} (hm : 0 < m) {n : ℕ} {r : ℝ}
    (hr : starR n + starW n ≤ r) : shellMass m n ≤ starCumMass m r := by
  unfold starCumMass shellMass
  have hnr : (n : ℝ) ≤ r := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))
    have h2 : (2 : ℝ) ^ n ≤ starR n := by
      unfold starR
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [starW_pos n]
  have hmem : n ∈ Finset.range (Nat.ceil (max r 0) + 1) := by
    rw [Finset.mem_range]
    have hleR : (n : ℝ) ≤ (Nat.ceil (max r 0) : ℝ) :=
      le_trans hnr (le_trans (le_max_left r 0) (Nat.le_ceil (max r 0)))
    have hle : n ≤ Nat.ceil (max r 0) := by exact_mod_cast hleR
    omega
  have hfilt : (shellStars m n).filter (fun p => norm3 p ≤ r) = shellStars m n := by
    rw [Finset.filter_eq_self]
    intro p hp
    exact le_trans (shellStars_norm_bounds hm hp).2.2 hr
  have hterm : m * ((shellStars m n).card : ℝ) =
      m * (((shellStars m n).filter fun p => norm3 p ≤ r).card : ℝ) := by
    rw [hfilt]
  rw [hterm]
  exact Finset.single_le_sum
    (f := fun k => m * (((shellStars m k).filter fun p => norm3 p ≤ r).card : ℝ))
    (fun _ _ => mul_nonneg hm.le (Nat.cast_nonneg _)) hmem

lemma tendsto_starCumMass_atTop {m : ℝ} (hm : 0 < m) : Tendsto (starCumMass m) atTop atTop := by
  rcases cubeA_lower_bounds hm with ⟨N₀, hN₀⟩
  rw [Filter.tendsto_atTop]
  intro M
  have hlim : Tendsto (fun n : ℕ => m * (starA n / starH m n - 1) ^ 3) atTop atTop := by
    have h1 : Tendsto (fun n => starA n / starH m n - 1) atTop atTop :=
      (tendsto_starA_div_starH hm).atTop_add tendsto_const_nhds
    have h3 : Tendsto (fun n => (starA n / starH m n - 1) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp h1
    exact Filter.Tendsto.const_mul_atTop hm h3
  rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hlim M) with ⟨N₁, hN₁⟩
  let n := max N₀ N₁
  refine Filter.eventually_atTop.mpr ⟨starR n + starW n, fun r hr => ?_⟩
  let x₀ : Pt3 := ![starR n + starW n / 2, 0, 0]
  have hnx : norm3 x₀ = starR n + starW n / 2 := by
    unfold norm3
    rw [Fin.sum_univ_three]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hpos : 0 ≤ starR n + starW n / 2 := by linarith [starR_pos n, starW_pos n]
    simp [Real.sqrt_sq hpos]
  have hbounds := hN₀ n (le_max_left _ _) x₀ (by rw [hnx]; linarith [starW_pos n])
    (by rw [hnx]; linarith [starW_pos n])
  have hcard : (starA n / starH m n - 1) ^ 3 ≤ ((shellStars m n).card : ℝ) := by
    have hsub : cubeStars m n x₀ (starA n) ⊆ shellStars m n := Finset.filter_subset _ _
    have hle : ((cubeStars m n x₀ (starA n)).card : ℝ) ≤ ((shellStars m n).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans hbounds.2.1 hle
  have hmass : M ≤ shellMass m n := by
    unfold shellMass
    exact le_trans (hN₁ n (le_max_right _ _)) (mul_le_mul_of_nonneg_left hcard hm.le)
  exact le_trans hmass (shellMass_le_starCumMass hm hr)

lemma sum_starW_le_two (N : ℕ) : ∑ k ∈ Finset.range (N + 1), starW k ≤ 2 * starW N := by
  induction N with
  | zero => simp [starW]
  | succ k ih =>
    rw [Finset.sum_range_succ, starW_succ]
    linarith [starW_pos k]

lemma starW_le_rpow_four_fifths (n : ℕ) : starW n ≤ (starR n) ^ ((4 : ℝ) / 5) := by
  have h5 : starW n ^ 5 = starR n ^ 4 := by
    unfold starW starR
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  have hpow : ((starR n) ^ ((4 : ℝ) / 5)) ^ 5 = starR n ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (starR_pos n).le]
    norm_num
  have hpos1 : 0 ≤ starW n := (starW_pos n).le
  have hpos2 : 0 ≤ (starR n) ^ ((4 : ℝ) / 5) := Real.rpow_nonneg (starR_pos n).le _
  have heq : starW n = (starR n) ^ ((4 : ℝ) / 5) := by
    have h := h5.trans hpow.symm
    have hinj := (StrictMonoOn.injOn (f := fun t : ℝ => t ^ 5) (s := Set.Ici 0)
      (fun a ha b _ hab => pow_lt_pow_left₀ hab (Set.mem_Ici.1 ha) (by norm_num)))
    exact hinj hpos1 hpos2 h
  exact le_of_eq heq

lemma starCumMass_le_rpow {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → starCumMass m s ≤ 2 * C * s ^ ((4 : ℝ) / 5) := by
  rcases exists_shellMass_const hm with ⟨C, hC, hCm⟩
  refine ⟨C, hC, fun s hs => ?_⟩
  unfold starCumMass
  let F := (Finset.range (Nat.ceil (max s 0) + 1)).filter fun n => 1 ≤ n ∧ starR n ≤ s
  have hsum_eq :
      ∑ n ∈ Finset.range (Nat.ceil (max s 0) + 1),
        m * (((shellStars m n).filter fun p => norm3 p ≤ s).card : ℝ)
      = ∑ n ∈ F, m * (((shellStars m n).filter fun p => norm3 p ≤ s).card : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnF
    rw [Finset.mem_filter] at hnF
    have hEmpty : ((shellStars m n).filter fun p => norm3 p ≤ s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have hnb := shellStars_norm_bounds hm hp
      push Not
      by_contra hle
      push Not at hle
      exact hnF ⟨hn, hnb.1, le_trans hnb.2.1 hle⟩
    simp [hEmpty]
  rw [hsum_eq]
  by_cases hFne : F.Nonempty
  · let nmax := F.max' hFne
    have hnmax_mem : nmax ∈ F := Finset.max'_mem F hFne
    have hnmax_R : starR nmax ≤ s := (Finset.mem_filter.mp hnmax_mem).2.2
    have hsub : F ⊆ Finset.range (nmax + 1) := by
      intro k hk
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' F k hk)
    calc ∑ n ∈ F, m * (((shellStars m n).filter fun p => norm3 p ≤ s).card : ℝ)
        ≤ ∑ n ∈ F, shellMass m n := by
          apply Finset.sum_le_sum
          intro n _
          unfold shellMass
          apply mul_le_mul_of_nonneg_left _ hm.le
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ ∑ n ∈ F, C * starW n := Finset.sum_le_sum fun n _ => hCm n
      _ ≤ ∑ n ∈ Finset.range (nmax + 1), C * starW n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg hC.le (starW_pos _).le
      _ = C * ∑ n ∈ Finset.range (nmax + 1), starW n := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (2 * starW nmax) := mul_le_mul_of_nonneg_left (sum_starW_le_two nmax) hC.le
      _ = 2 * C * starW nmax := by ring
      _ ≤ 2 * C * (starR nmax) ^ ((4 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left (starW_le_rpow_four_fifths nmax) (by positivity)
      _ ≤ 2 * C * s ^ ((4 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (starR_pos nmax).le hnmax_R (by norm_num)) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hFne
    rw [hFne, Finset.sum_empty]
    positivity

/-- Clause (vii): the radial Gauss potential `starGaussPot K m r` has a finite limit as `r → ∞`. -/
lemma starGaussPot_tendsto {K m : ℝ} (_hK : 0 < K) (hm : 0 < m) :
    ∃ L : ℝ, Tendsto (starGaussPot K m) atTop (𝓝 L) := by
  rcases starCumMass_le_rpow hm with ⟨C, hC, hCbound⟩
  let f : ℝ → ℝ := fun s => starCumMass m s / s ^ 2
  let g : ℝ → ℝ := fun s => (2 * C) * s ^ (-(6 : ℝ) / 5)
  have hg_int : IntegrableOn g (Set.Ioi 1) volume := by
    have hpow : IntegrableOn (fun s : ℝ => s ^ (-(6 : ℝ) / 5)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : -(6 : ℝ) / 5 < -1) (by norm_num : (0 : ℝ) < 1)
    exact hpow.const_mul (2 * C)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 1)) := by
    have h1 : Measurable (starCumMass m) := (starCumMass_mono hm).measurable
    have h2 : Measurable (fun s : ℝ => s ^ 2) := measurable_id.pow_const 2
    exact (h1.div h2).aestronglyMeasurable
  have hf_bound : ∀ᵐ s ∂(volume.restrict (Set.Ioi 1)), ‖f s‖ ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs1 : 1 ≤ s := le_of_lt hs
    have hspos : 0 < s := lt_trans zero_lt_one hs
    have hfnn : 0 ≤ f s := div_nonneg (starCumMass_nonneg hm s) (sq_nonneg s)
    rw [Real.norm_of_nonneg hfnn]
    have hrew : s ^ ((4 : ℝ) / 5) / s ^ 2 = s ^ (-(6 : ℝ) / 5) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_sub hspos]
      norm_num
    calc f s = starCumMass m s / s ^ 2 := rfl
      _ ≤ (2 * C * s ^ ((4 : ℝ) / 5)) / s ^ 2 :=
          div_le_div_of_nonneg_right (hCbound s hs1) (sq_nonneg s)
      _ = 2 * C * (s ^ ((4 : ℝ) / 5) / s ^ 2) := by ring
      _ = g s := by rw [hrew]
  have hf_int : IntegrableOn f (Set.Ioi 1) volume :=
    Integrable.mono' hg_int hf_meas hf_bound
  have hlim : Tendsto (fun r : ℝ => ∫ s in (1 : ℝ)..r, f s) atTop (𝓝 (∫ s in Set.Ioi 1, f s)) :=
    intervalIntegral_tendsto_integral_Ioi 1 hf_int tendsto_id
  refine ⟨K * ∫ s in Set.Ioi 1, f s, ?_⟩
  unfold starGaussPot
  exact hlim.const_mul K

/-! ## 7. Exact 3D discrete Newtonian potential: summability and decay to 0 -/

lemma sum_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + (∑ a ∈ t, f a) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact le_trans (sum_union_le_add (t i) (s.biUnion t) f hf) (add_le_add (le_refl _) ih)

lemma shellPotTerm_nonneg {K m : ℝ} (hK : 0 < K) (hm : 0 < m) (n : ℕ) (x : Pt3) :
    0 ≤ shellPotTerm K m n x := by
  unfold shellPotTerm
  exact mul_nonneg hK.le (Finset.sum_nonneg fun p _ => div_nonneg hm.le (dist3_nonneg x p))

lemma shellPotTerm_le_of_dist_ge {K m d : ℝ} (hK : 0 < K) (hm : 0 < m) (hd : 0 < d)
    {n : ℕ} {x : Pt3} (hdist : ∀ p ∈ shellStars m n, d ≤ dist3 x p) :
    shellPotTerm K m n x ≤ K * shellMass m n / d := by
  unfold shellPotTerm shellMass
  have hsum : ∑ p ∈ shellStars m n, m / dist3 x p ≤ ((shellStars m n).card : ℝ) * (m / d) := by
    calc ∑ p ∈ shellStars m n, m / dist3 x p
        ≤ ∑ _p ∈ shellStars m n, (m / d) :=
          Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_left hm.le hd (hdist p hp)
      _ = ((shellStars m n).card : ℝ) * (m / d) := by simp
  calc K * ∑ p ∈ shellStars m n, m / dist3 x p
      ≤ K * (((shellStars m n).card : ℝ) * (m / d)) := mul_le_mul_of_nonneg_left hsum hK.le
    _ = K * (m * ((shellStars m n).card : ℝ)) / d := by ring

lemma shellPotTerm_le_outer {K m C : ℝ} (hK : 0 < K) (hm : 0 < m)
    (hCm : ∀ n, shellMass m n ≤ C * starW n) {n : ℕ} {x : Pt3}
    (houter : 2 * norm3 x ≤ starR n) :
    shellPotTerm K m n x ≤ 2 * K * C * ((1 : ℝ) / 8) ^ n := by
  have hdist : ∀ p ∈ shellStars m n, starR n / 2 ≤ dist3 x p := by
    intro p hp
    have hplo := (shellStars_norm_bounds hm hp).2.1
    have htri := norm3_sub_le_dist3 p x
    rw [dist3_comm] at htri
    linarith
  have h1 := shellPotTerm_le_of_dist_ge hK hm (by linarith [starR_pos n]) hdist
  have h2 : K * shellMass m n / (starR n / 2) ≤ 2 * K * C * (starW n / starR n) := by
    have hle : K * shellMass m n ≤ K * (C * starW n) := mul_le_mul_of_nonneg_left (hCm n) hK.le
    calc K * shellMass m n / (starR n / 2)
        ≤ (K * (C * starW n)) / (starR n / 2) :=
          div_le_div_of_nonneg_right hle (by linarith [starR_pos n])
      _ = 2 * K * C * (starW n / starR n) := by ring
  rw [starW_div_starR] at h2
  exact le_trans h1 h2

lemma shellPotTerm_le_inner {K m C : ℝ} (hK : 0 < K) (hm : 0 < m)
    (hCm : ∀ n, shellMass m n ≤ C * starW n) {n : ℕ} {x : Pt3}
    (hinner : 4 * starR n ≤ norm3 x) :
    shellPotTerm K m n x ≤ 2 * K * C * starW n / norm3 x := by
  have hxpos : 0 < norm3 x := lt_of_lt_of_le (by linarith [starR_pos n]) hinner
  have hdist : ∀ p ∈ shellStars m n, norm3 x / 2 ≤ dist3 x p := by
    intro p hp
    have hphi := (shellStars_norm_bounds hm hp).2.2
    have htri := norm3_sub_le_dist3 x p
    linarith [starW_le_starR n]
  have h1 := shellPotTerm_le_of_dist_ge hK hm (by linarith) hdist
  have h2 : K * shellMass m n / (norm3 x / 2) ≤ 2 * K * C * starW n / norm3 x := by
    have hle : K * shellMass m n ≤ K * (C * starW n) := mul_le_mul_of_nonneg_left (hCm n) hK.le
    calc K * shellMass m n / (norm3 x / 2)
        ≤ (K * (C * starW n)) / (norm3 x / 2) := div_le_div_of_nonneg_right hle (by linarith)
      _ = 2 * K * C * starW n / norm3 x := by ring
  exact le_trans h1 h2

/-- Clause (vi)(a): shell-by-shell summability of the 3D discrete Newtonian potential at every point. -/
lemma shellPotTerm_summable {K m : ℝ} (hK : 0 < K) (hm : 0 < m) (x : Pt3) :
    Summable (fun n => shellPotTerm K m n x) := by
  rcases exists_shellMass_const hm with ⟨C, hC, hCm⟩
  have hRlim : Tendsto starR atTop atTop := by
    have : starR = fun n => ((2 : ℝ) ^ 15) ^ n := by ext n; unfold starR; rw [← pow_mul]
    rw [this]; exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hRlim (2 * norm3 x)) with ⟨N₀, hN₀⟩
  rw [← summable_nat_add_iff N₀]
  have hgeom : Summable (fun k : ℕ => (2 * K * C) * ((1 : ℝ) / 8) ^ (k + N₀)) := by
    have h0 : Summable (fun n : ℕ => (2 * K * C) * ((1 : ℝ) / 8) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    exact (summable_nat_add_iff N₀).mpr h0
  exact Summable.of_nonneg_of_le (fun k => shellPotTerm_nonneg hK hm (k + N₀) x)
    (fun k => shellPotTerm_le_outer hK hm hCm (hN₀ (k + N₀) (by omega))) hgeom

/-- Single near-shell bound: for `n` large enough (`n ≥ N_near`), any `x` with `starR n / 2 ≤ norm3 x`
outside the excluded balls `dist3 x p < 2^n` has `shellPotTerm K m n x ≤ K * D_m * (1/2)^n`. -/
lemma near_shellPotTerm_bound {K m : ℝ} (hK : 0 < K) (hm : 0 < m) :
    ∃ (N_near : ℕ) (D_m : ℝ), 0 < D_m ∧ ∀ n : ℕ, N_near ≤ n → ∀ x : Pt3,
      starR n / 2 ≤ norm3 x →
      (∀ p ∈ shellStars m n, (2 : ℝ) ^ n ≤ dist3 x p) →
        shellPotTerm K m n x ≤ K * D_m * ((1 : ℝ) / 2) ^ n := by
  -- Pick N₁ so that starH m n ≤ starW n for all n ≥ N₁
  have h4lim : Tendsto (fun n : ℕ => (4 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp h4lim (m ^ ((1 : ℝ) / 3))) with ⟨N₁, hN₁⟩
  -- Pick L₀ so that (m^(1/3))⁻¹ ≤ 2^L₀
  have h2lim : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rcases (Filter.tendsto_atTop.mp h2lim ((m ^ ((1 : ℝ) / 3))⁻¹)).exists with ⟨L₀, hL₀⟩
  let C_A1 : ℝ := 125 * ((2 : ℝ) ^ (L₀ + 1) * m ^ ((1 : ℝ) / 3)) ^ 2
  let D_m : ℝ := 27 * m + C_A1 + 4850
  refine ⟨max N₁ 2, D_m, by positivity, fun n hn x hxR hexcl => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  let h := starH m n
  let R := starR n
  let W := starW n
  have hh : 0 < h := starH_pos hm n
  have hR : 0 < R := starR_pos n
  have hW : 0 < W := starW_pos n
  have hWR : W ≤ R := starW_le_starR n
  have hhW : h ≤ W := by
    show starH m n ≤ starW n
    unfold starH starW
    have h4 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hpow : (2 : ℝ) ^ (12 * n) = (4 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) := by
      have h4eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [h4eq, ← pow_add]; congr 1; ring
    rw [hpow]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hcube : h ^ 3 = m * R ^ 2 := starH_cube hm n
  -- Split shellStars m n into 4 zones by distance from x
  let A0 := (shellStars m n).filter fun p => dist3 x p < h
  let A1 := (shellStars m n).filter fun p => h ≤ dist3 x p ∧ dist3 x p < 2 * W
  let Bz := (shellStars m n).filter fun p => 2 * W ≤ dist3 x p ∧ dist3 x p < R / 8
  let Cf := (shellStars m n).filter fun p => R / 8 ≤ dist3 x p
  have hsplit : ∑ p ∈ shellStars m n, m / dist3 x p ≤
      (∑ p ∈ A0, m / dist3 x p) + (∑ p ∈ A1, m / dist3 x p)
      + (∑ p ∈ Bz, m / dist3 x p) + (∑ p ∈ Cf, m / dist3 x p) := by
    have hcov : shellStars m n ⊆ ((A0 ∪ A1) ∪ Bz) ∪ Cf := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, A0, A1, Bz, Cf]
      by_cases h1 : dist3 x p < h
      · exact Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))
      · push Not at h1
        by_cases h2 : dist3 x p < 2 * W
        · exact Or.inl (Or.inl (Or.inr ⟨hp, h1, h2⟩))
        · push Not at h2
          by_cases h3 : dist3 x p < R / 8
          · exact Or.inl (Or.inr ⟨hp, h2, h3⟩)
          · push Not at h3
            exact Or.inr ⟨hp, h3⟩
    have hnn : ∀ p, 0 ≤ m / dist3 x p := fun p => div_nonneg hm.le (dist3_nonneg x p)
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p _ _ => hnn p)
    have hu1 := sum_union_le_add ((A0 ∪ A1) ∪ Bz) Cf (fun p => m / dist3 x p) hnn
    have hu2 := sum_union_le_add (A0 ∪ A1) Bz (fun p => m / dist3 x p) hnn
    have hu3 := sum_union_le_add A0 A1 (fun p => m / dist3 x p) hnn
    linarith
  -- Zone A0: dist3 x p < h. At most 27 lattice points, each with dist3 x p ≥ 2^n.
  have hA0 : ∑ p ∈ A0, m / dist3 x p ≤ 27 * m * ((1 : ℝ) / 2) ^ n := by
    let S0 := (shellIdx m n).filter fun k => dist3 x (latPt h k) < h
    have hcard_eq : A0.card = S0.card := by
      have himg : A0 = S0.image (latPt h) := by
        ext p; simp only [A0, S0, shellStars, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hd⟩; exact ⟨k, ⟨hk, hd⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hd⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hd⟩
      rw [himg, Finset.card_image_of_injective _ (latPt_injective hh)]
    have hS0 : (S0.card : ℝ) ≤ 27 := by
      have hc := card_cube_int_le (S := S0) (x := x) (h := h) (D := h) hh hh.le (fun k hk i => by
        have hd := (Finset.mem_filter.mp hk).2
        have hi := abs_sub_le_dist3 (latPt h k) x i
        rw [dist3_comm] at hi
        exact le_trans hi hd.le)
      have hsimp : 2 * h / h + 1 = 3 := by field_simp; ring
      rw [hsimp] at hc; norm_num at hc; exact_mod_cast hc
    have hsum : ∑ p ∈ A0, m / dist3 x p ≤ (A0.card : ℝ) * (m / (2 : ℝ) ^ n) := by
      calc ∑ p ∈ A0, m / dist3 x p
          ≤ ∑ _p ∈ A0, (m / (2 : ℝ) ^ n) := Finset.sum_le_sum fun p hp =>
            div_le_div_of_nonneg_left hm.le (by positivity) (hexcl p (Finset.mem_filter.mp hp).1)
        _ = (A0.card : ℝ) * (m / (2 : ℝ) ^ n) := by simp
    have hpow : m / (2 : ℝ) ^ n = m * ((1 : ℝ) / 2) ^ n := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hcard_eq, hpow] at hsum
    calc ∑ p ∈ A0, m / dist3 x p ≤ (S0.card : ℝ) * (m * ((1 : ℝ) / 2) ^ n) := hsum
      _ ≤ 27 * (m * ((1 : ℝ) / 2) ^ n) := mul_le_mul_of_nonneg_right hS0 (by positivity)
      _ = 27 * m * ((1 : ℝ) / 2) ^ n := by ring
  -- Zone A1: h ≤ dist3 x p < 2 * W. Dyadic cover j ∈ range (2 * n + L₀ + 1).
  have hA1 : ∑ p ∈ A1, m / dist3 x p ≤ C_A1 * ((1 : ℝ) / 2) ^ n := by
    let J := 2 * n + L₀ + 1
    let Dj (j : ℕ) := (shellStars m n).filter fun p => (2 : ℝ) ^ j * h ≤ dist3 x p ∧ dist3 x p < (2 : ℝ) ^ (j + 1) * h
    have hJcov : 2 * W ≤ (2 : ℝ) ^ J * h := by
      have hmL : (1 : ℝ) ≤ (2 : ℝ) ^ L₀ * m ^ ((1 : ℝ) / 3) := by
        have hmpos : 0 < m ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm _
        have := (inv_le_iff_one_le_mul₀ hmpos).mp hL₀
        linarith
      have hpow : (2 : ℝ) ^ J * h = 2 * ((2 : ℝ) ^ L₀ * m ^ ((1 : ℝ) / 3)) * W := by
        show (2 : ℝ) ^ (2 * n + L₀ + 1) * (m ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (10 * n)) =
            2 * ((2 : ℝ) ^ L₀ * m ^ ((1 : ℝ) / 3)) * (2 : ℝ) ^ (12 * n)
        have h2eq : (2 : ℝ) ^ (2 * n + L₀ + 1) * (2 : ℝ) ^ (10 * n) = 2 * (2 : ℝ) ^ L₀ * (2 : ℝ) ^ (12 * n) := by
          rw [← pow_add, show 2 * n + L₀ + 1 + 10 * n = 1 + L₀ + 12 * n by ring, pow_add, pow_add, pow_one]
        calc (2 : ℝ) ^ (2 * n + L₀ + 1) * (m ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (10 * n))
            = m ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ (2 * n + L₀ + 1) * (2 : ℝ) ^ (10 * n)) := by ring
          _ = m ^ ((1 : ℝ) / 3) * (2 * (2 : ℝ) ^ L₀ * (2 : ℝ) ^ (12 * n)) := by rw [h2eq]
          _ = 2 * ((2 : ℝ) ^ L₀ * m ^ ((1 : ℝ) / 3)) * (2 : ℝ) ^ (12 * n) := by ring
      rw [hpow]
      nlinarith
    have hcovA1 : A1 ⊆ (Finset.range J).biUnion Dj := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hps, hlo, hhi⟩
      have hlt : dist3 x p < (2 : ℝ) ^ J * h := lt_of_lt_of_le hhi hJcov
      -- Find largest j < J with 2^j * h ≤ dist3 x p
      have hex : ∃ j : ℕ, j < J ∧ (2 : ℝ) ^ j * h ≤ dist3 x p ∧ dist3 x p < (2 : ℝ) ^ (j + 1) * h := by
        have hstep : ∀ M : ℕ, (2 : ℝ) ^ 0 * h ≤ dist3 x p → dist3 x p < (2 : ℝ) ^ M * h →
            ∃ j < M, (2 : ℝ) ^ j * h ≤ dist3 x p ∧ dist3 x p < (2 : ℝ) ^ (j + 1) * h := by
          intro M
          induction M with
          | zero => intro h0 hlt0; linarith
          | succ k ih =>
            intro h0 hltk
            by_cases hk : dist3 x p < (2 : ℝ) ^ k * h
            · rcases ih h0 hk with ⟨j, hj, h1, h2⟩
              exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
            · push Not at hk
              exact ⟨k, Nat.lt_succ_self k, hk, hltk⟩
        exact hstep J (by simpa using hlo) hlt
      rcases hex with ⟨j, hj, h1, h2⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hps, h1, h2⟩⟩
    have hDj : ∀ j : ℕ, ∑ p ∈ Dj j, m / dist3 x p ≤ 125 * (m / h) * (4 : ℝ) ^ j := by
      intro j
      let Sj := (shellIdx m n).filter fun k =>
        (2 : ℝ) ^ j * h ≤ dist3 x (latPt h k) ∧ dist3 x (latPt h k) < (2 : ℝ) ^ (j + 1) * h
      have hcard_eq : (Dj j).card = Sj.card := by
        have himg : Dj j = Sj.image (latPt h) := by
          ext p; simp only [Dj, Sj, shellStars, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨k, hk, rfl⟩, hd⟩; exact ⟨k, ⟨hk, hd⟩, rfl⟩
          · rintro ⟨k, ⟨hk, hd⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hd⟩
        rw [himg, Finset.card_image_of_injective _ (latPt_injective hh)]
      have hSj : (Sj.card : ℝ) ≤ 125 * (8 : ℝ) ^ j := by
        have hc := card_cube_int_le (S := Sj) (x := x) (h := h) (D := (2 : ℝ) ^ (j + 1) * h)
          hh (by positivity) (fun k hk i => by
            have hd := (Finset.mem_filter.mp hk).2.2
            have hi := abs_sub_le_dist3 (latPt h k) x i
            rw [dist3_comm] at hi
            exact le_trans hi hd.le)
        have hsimp : 2 * ((2 : ℝ) ^ (j + 1) * h) / h + 1 ≤ 5 * (2 : ℝ) ^ j := by
          have hdiv : 2 * ((2 : ℝ) ^ (j + 1) * h) / h = 4 * (2 : ℝ) ^ j := by
            rw [pow_succ]; field_simp; ring
          rw [hdiv]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          linarith
        have hpow3 : (2 * ((2 : ℝ) ^ (j + 1) * h) / h + 1) ^ 3 ≤ (5 * (2 : ℝ) ^ j) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hsimp 3
        have h8 : (5 * (2 : ℝ) ^ j) ^ 3 = 125 * (8 : ℝ) ^ j := by
          rw [mul_pow, ← pow_mul, mul_comm j 3, pow_mul]; norm_num
        exact le_trans hc (h8 ▸ hpow3)
      calc ∑ p ∈ Dj j, m / dist3 x p
          ≤ ∑ _p ∈ Dj j, (m / ((2 : ℝ) ^ j * h)) :=
            Finset.sum_le_sum fun p hp =>
              div_le_div_of_nonneg_left hm.le (by positivity) (Finset.mem_filter.mp hp).2.1
        _ = (Sj.card : ℝ) * (m / ((2 : ℝ) ^ j * h)) := by simp [hcard_eq]
        _ ≤ (125 * (8 : ℝ) ^ j) * (m / ((2 : ℝ) ^ j * h)) :=
            mul_le_mul_of_nonneg_right hSj (by positivity)
        _ = 125 * (m / h) * (4 : ℝ) ^ j := by
            have h82 : (8 : ℝ) ^ j / (2 : ℝ) ^ j = (4 : ℝ) ^ j := by
              rw [← div_pow]; congr 1; norm_num
            have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
            calc (125 * (8 : ℝ) ^ j) * (m / ((2 : ℝ) ^ j * h))
                = 125 * (m / h) * ((8 : ℝ) ^ j / (2 : ℝ) ^ j) := by field_simp
              _ = 125 * (m / h) * (4 : ℝ) ^ j := by rw [h82]
    have hsum4 : ∑ j ∈ Finset.range J, (4 : ℝ) ^ j ≤ (4 : ℝ) ^ J := by
      have hgeom := geom_sum_eq (show (4 : ℝ) ≠ 1 by norm_num) J
      rw [hgeom]
      have : (4 : ℝ) ^ J - 1 ≤ 3 * (4 : ℝ) ^ J := by linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ J by positivity]
      linarith
    have hsumA1 : ∑ p ∈ A1, m / dist3 x p ≤ ∑ j ∈ Finset.range J, ∑ p ∈ Dj j, m / dist3 x p := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcovA1
        (fun p _ _ => div_nonneg hm.le (dist3_nonneg x p))
      have h2 := sum_biUnion_le_sum (Finset.range J) Dj
        (fun p => m / dist3 x p) (fun p => div_nonneg hm.le (dist3_nonneg x p))
      exact le_trans h1 h2
    have h4J : (4 : ℝ) ^ J = ((2 : ℝ) ^ (L₀ + 1) * m ^ ((1 : ℝ) / 3)) ^ 2 * (W / h) ^ 2 := by
      have hJ2 : (2 : ℝ) ^ J = ((2 : ℝ) ^ (L₀ + 1) * m ^ ((1 : ℝ) / 3)) * (W / h) := by
        show (2 : ℝ) ^ (2 * n + L₀ + 1) =
            ((2 : ℝ) ^ (L₀ + 1) * m ^ ((1 : ℝ) / 3)) * ((2 : ℝ) ^ (12 * n) / (m ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (10 * n)))
        have hmpos : (0 : ℝ) < m ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm _
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (10 * n) := by positivity
        field_simp
        rw [← pow_add, ← pow_add]; congr 1; ring
      have hsq : (4 : ℝ) ^ J = ((2 : ℝ) ^ J) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 J, pow_mul]
      rw [hsq, hJ2, mul_pow]
    calc ∑ p ∈ A1, m / dist3 x p
        ≤ ∑ j ∈ Finset.range J, 125 * (m / h) * (4 : ℝ) ^ j :=
          le_trans hsumA1 (Finset.sum_le_sum fun j _ => hDj j)
      _ = 125 * (m / h) * ∑ j ∈ Finset.range J, (4 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ 125 * (m / h) * (4 : ℝ) ^ J := mul_le_mul_of_nonneg_left hsum4 (by positivity)
      _ = C_A1 * (m * W ^ 2 / h ^ 3) := by
          rw [h4J]; dsimp only [C_A1]; field_simp
      _ = C_A1 * (W / R) ^ 2 := by
          rw [hcube]; field_simp
      _ = C_A1 * (((1 : ℝ) / 8) ^ n) ^ 2 := by rw [starW_div_starR]
      _ ≤ C_A1 * ((1 : ℝ) / 2) ^ n := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h18 : ((1 : ℝ) / 8) ^ n ≤ ((1 : ℝ) / 2) ^ n :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) n
          have h18_1 : ((1 : ℝ) / 8) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [show (0 : ℝ) ≤ ((1 : ℝ) / 8) ^ n by positivity]
  -- Zone Bz: 2 * W ≤ dist3 x p < R / 8. Dyadic cover k ∈ Ico 1 (3 * n - 3).
  have hBz : ∑ p ∈ Bz, m / dist3 x p ≤ 50 * ((1 : ℝ) / 2) ^ n := by
    let Ktop := 3 * n - 3
    let Bk (k : ℕ) := (shellStars m n).filter fun p => (2 : ℝ) ^ k * W ≤ dist3 x p ∧ dist3 x p < (2 : ℝ) ^ (k + 1) * W
    have hKeq : (2 : ℝ) ^ Ktop * W = R / 8 := by
      show (2 : ℝ) ^ (3 * n - 3) * (2 : ℝ) ^ (12 * n) = (2 : ℝ) ^ (15 * n) / 8
      rw [← pow_add, show 3 * n - 3 + 12 * n = 15 * n - 3 by omega]
      have h15 : 15 * n = (15 * n - 3) + 3 := by omega
      nth_rw 2 [h15]
      rw [pow_add]; norm_num
    have hcovB : Bz ⊆ (Finset.Ico 1 Ktop).biUnion Bk := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hps, hlo, hhi⟩
      have hlt : dist3 x p < (2 : ℝ) ^ Ktop * W := hKeq.symm ▸ hhi
      have hex : ∃ k, 1 ≤ k ∧ k < Ktop ∧ (2 : ℝ) ^ k * W ≤ dist3 x p ∧ dist3 x p < (2 : ℝ) ^ (k + 1) * W := by
        have hstep : ∀ M : ℕ, 1 ≤ M → (2 : ℝ) ^ 1 * W ≤ dist3 x p → dist3 x p < (2 : ℝ) ^ M * W →
            ∃ k, 1 ≤ k ∧ k < M ∧ (2 : ℝ) ^ k * W ≤ dist3 x p ∧ dist3 x p < (2 : ℝ) ^ (k + 1) * W := by
          intro M
          induction M with
          | zero => intro h1; omega
          | succ r ih =>
            intro _ h1 hltr
            by_cases hr1 : r = 0
            · subst hr1; simp at h1 hltr; linarith
            · by_cases hlt' : dist3 x p < (2 : ℝ) ^ r * W
              · rcases ih (by omega) h1 hlt' with ⟨k, hk1, hkr, ha, hb⟩
                exact ⟨k, hk1, Nat.lt_succ_of_lt hkr, ha, hb⟩
              · push Not at hlt'
                exact ⟨r, by omega, Nat.lt_succ_self r, hlt', hltr⟩
        exact hstep Ktop (by omega) (by simpa using hlo) hlt
      rcases hex with ⟨k, hk1, hk2, h1, h2⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk1, hk2⟩, Finset.mem_filter.mpr ⟨hps, h1, h2⟩⟩
    -- Pick dominant coordinate i₀ of x: |x i₀| ≥ norm3 x / 2 ≥ R / 4
    rcases exists_coord_ge_half_norm3 x with ⟨i₀, hi₀⟩
    have hiR : R / 4 ≤ |x i₀| := by linarith
    let s : ℝ := if 0 ≤ x i₀ then 1 else -1
    have hs : s = 1 ∨ s = -1 := by by_cases h0 : 0 ≤ x i₀ <;> simp [s, h0]
    have hxs : R / 4 ≤ s * x i₀ := by
      by_cases h0 : 0 ≤ x i₀
      · simp only [s, h0, ↓reduceIte, one_mul]; rwa [abs_of_nonneg h0] at hiR
      · simp only [s, h0, ↓reduceIte]; rw [abs_of_neg (lt_of_not_ge h0)] at hiR; linarith
    have hBk : ∀ k ∈ Finset.Ico 1 Ktop,
        ∑ p ∈ Bk k, m / dist3 x p ≤ 325 * (m * W ^ 2 / h ^ 3) * (2 : ℝ) ^ k := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk2 : k < Ktop := (Finset.mem_Ico.mp hk).2
      have htop : (2 : ℝ) ^ (k + 1) * W ≤ R / 8 := by
        rw [← hKeq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk2)) hW.le
      let Sk := (shellIdx m n).filter fun q =>
        (2 : ℝ) ^ k * W ≤ dist3 x (latPt h q) ∧ dist3 x (latPt h q) < (2 : ℝ) ^ (k + 1) * W
      have hcard_eq : (Bk k).card = Sk.card := by
        have himg : Bk k = Sk.image (latPt h) := by
          ext p; simp only [Bk, Sk, shellStars, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨q, hq, rfl⟩, hd⟩; exact ⟨q, ⟨hq, hd⟩, rfl⟩
          · rintro ⟨q, ⟨hq, hd⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hd⟩
        rw [himg, Finset.card_image_of_injective _ (latPt_injective hh)]
      have hSk := card_shell_cone_le (S := Sk) (x := x) (h := h) (R := R) (W := W)
        (c := R / 8) (D := (2 : ℝ) ^ (k + 1) * W) (s := s) (i₀ := i₀)
        hh hR hW hWR (by linarith) (by positivity) hs
        (fun q hq => (mem_shellIdx_iff hm hn1 q).mp (Finset.mem_filter.mp hq).1)
        (fun q hq => by
          have hd : dist3 x (latPt h q) < R / 8 := lt_of_lt_of_le (Finset.mem_filter.mp hq).2.2 htop
          have hi := abs_le.mp (le_trans (abs_sub_le_dist3 x (latPt h q) i₀) hd.le)
          rcases hs with h1 | h1 <;> rw [h1] at hxs ⊢ <;> simp only [latPt] at hi ⊢ <;> linarith)
        (fun q hq j _ => by
          have hd := (Finset.mem_filter.mp hq).2.2
          have hi := abs_sub_le_dist3 (latPt h q) x j
          rw [dist3_comm] at hi
          exact le_trans hi hd.le)
      have h1 : 2 * ((2 : ℝ) ^ (k + 1) * W) / h + 1 ≤ 5 * (2 : ℝ) ^ k * W / h := by
        have hdiv : 2 * ((2 : ℝ) ^ (k + 1) * W) / h = 4 * (2 : ℝ) ^ k * W / h := by
          rw [pow_succ]; ring
        rw [hdiv, div_add_one hh.ne', div_le_div_iff_of_pos_right hh]
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have h2 : 3 * R * W / (2 * (R / 8) * h) + 1 ≤ 13 * W / h := by
        have hsimp : 3 * R * W / (2 * (R / 8) * h) = 12 * W / h := by field_simp; ring
        rw [hsimp, div_add_one hh.ne', div_le_div_iff_of_pos_right hh]; linarith
      have hSk_bound : (Sk.card : ℝ) ≤ 325 * (4 : ℝ) ^ k * W ^ 3 / h ^ 3 := by
        have hsq : (2 * ((2 : ℝ) ^ (k + 1) * W) / h + 1) ^ 2 ≤ (5 * (2 : ℝ) ^ k * W / h) ^ 2 := by
          have : 0 ≤ 2 * ((2 : ℝ) ^ (k + 1) * W) / h + 1 := by positivity
          nlinarith
        have hprod := mul_le_mul hsq h2 (by positivity) (by positivity)
        have hident : (5 * (2 : ℝ) ^ k * W / h) ^ 2 * (13 * W / h) = 325 * (4 : ℝ) ^ k * W ^ 3 / h ^ 3 := by
          have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
          calc (5 * (2 : ℝ) ^ k * W / h) ^ 2 * (13 * W / h)
              = 325 * ((2 : ℝ) ^ k) ^ 2 * W ^ 3 / h ^ 3 := by ring
            _ = 325 * (4 : ℝ) ^ k * W ^ 3 / h ^ 3 := by rw [h4k]
        exact le_trans hSk (hident ▸ hprod)
      calc ∑ p ∈ Bk k, m / dist3 x p
          ≤ ∑ _p ∈ Bk k, (m / ((2 : ℝ) ^ k * W)) :=
            Finset.sum_le_sum fun p hp =>
              div_le_div_of_nonneg_left hm.le (by positivity) (Finset.mem_filter.mp hp).2.1
        _ = (Sk.card : ℝ) * (m / ((2 : ℝ) ^ k * W)) := by simp [hcard_eq]
        _ ≤ (325 * (4 : ℝ) ^ k * W ^ 3 / h ^ 3) * (m / ((2 : ℝ) ^ k * W)) :=
            mul_le_mul_of_nonneg_right hSk_bound (by positivity)
        _ = 325 * (m * W ^ 2 / h ^ 3) * (2 : ℝ) ^ k := by
            have h42 : (4 : ℝ) ^ k / (2 : ℝ) ^ k = (2 : ℝ) ^ k := by
              rw [← div_pow]; congr 1; norm_num
            have hne1 : (2 : ℝ) ^ k ≠ 0 := by positivity
            have hne2 : W ≠ 0 := hW.ne'
            have hne3 : h ^ 3 ≠ 0 := pow_ne_zero 3 hh.ne'
            calc (325 * (4 : ℝ) ^ k * W ^ 3 / h ^ 3) * (m / ((2 : ℝ) ^ k * W))
                = 325 * (m * W ^ 2 / h ^ 3) * ((4 : ℝ) ^ k / (2 : ℝ) ^ k) := by field_simp
              _ = 325 * (m * W ^ 2 / h ^ 3) * (2 : ℝ) ^ k := by rw [h42]
    have hsumB : ∑ p ∈ Bz, m / dist3 x p ≤ ∑ k ∈ Finset.Ico 1 Ktop, ∑ p ∈ Bk k, m / dist3 x p := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcovB
        (fun p _ _ => div_nonneg hm.le (dist3_nonneg x p))
      have h2 := sum_biUnion_le_sum (Finset.Ico 1 Ktop) Bk
        (fun p => m / dist3 x p) (fun p => div_nonneg hm.le (dist3_nonneg x p))
      exact le_trans h1 h2
    have hsum2 : ∑ k ∈ Finset.Ico 1 Ktop, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ Ktop := by
      have hsub : Finset.Ico 1 Ktop ⊆ Finset.range Ktop := fun k hk =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun k : ℕ => (2 : ℝ) ^ k) (fun k _ _ => pow_nonneg (by norm_num) k)
      have hgeom := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) Ktop
      rw [hgeom] at hle
      linarith
    calc ∑ p ∈ Bz, m / dist3 x p
        ≤ ∑ k ∈ Finset.Ico 1 Ktop, 325 * (m * W ^ 2 / h ^ 3) * (2 : ℝ) ^ k :=
          le_trans hsumB (Finset.sum_le_sum hBk)
      _ = 325 * (m * W ^ 2 / h ^ 3) * ∑ k ∈ Finset.Ico 1 Ktop, (2 : ℝ) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 325 * (m * W ^ 2 / h ^ 3) * (2 : ℝ) ^ Ktop :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = 325 * (m * W / h ^ 3) * ((2 : ℝ) ^ Ktop * W) := by ring
      _ = 325 * (m * W / (m * R ^ 2)) * (R / 8) := by rw [hcube, hKeq]
      _ = (325 / 8) * (W / R) := by field_simp
      _ = (325 / 8) * ((1 : ℝ) / 8) ^ n := by rw [starW_div_starR]
      _ ≤ 50 * ((1 : ℝ) / 2) ^ n := by
          have h18 : ((1 : ℝ) / 8) ^ n ≤ ((1 : ℝ) / 2) ^ n :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) n
          nlinarith [show (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n by positivity]
  -- Zone Cf: R / 8 ≤ dist3 x p.
  have hCf : ∑ p ∈ Cf, m / dist3 x p ≤ 4800 * ((1 : ℝ) / 2) ^ n := by
    have hcard : (Cf.card : ℝ) ≤ ((shellStars m n).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hmass : m * (Cf.card : ℝ) ≤ 600 * W :=
      le_trans (mul_le_mul_of_nonneg_left hcard hm.le) (shellMass_le hm hn1 hhW)
    calc ∑ p ∈ Cf, m / dist3 x p
        ≤ ∑ _p ∈ Cf, (m / (R / 8)) :=
          Finset.sum_le_sum fun p hp =>
            div_le_div_of_nonneg_left hm.le (by linarith) (Finset.mem_filter.mp hp).2
      _ = m * (Cf.card : ℝ) / (R / 8) := by simp; ring
      _ ≤ (600 * W) / (R / 8) := div_le_div_of_nonneg_right hmass (by linarith)
      _ = 4800 * (W / R) := by ring
      _ = 4800 * ((1 : ℝ) / 8) ^ n := by rw [starW_div_starR]
      _ ≤ 4800 * ((1 : ℝ) / 2) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by norm_num)
  -- Combine all 4 zones
  unfold shellPotTerm
  have htot : ∑ p ∈ shellStars m n, m / dist3 x p ≤ D_m * ((1 : ℝ) / 2) ^ n := by
    dsimp only [D_m]
    linarith
  calc K * ∑ p ∈ shellStars m n, m / dist3 x p
      ≤ K * (D_m * ((1 : ℝ) / 2) ^ n) := mul_le_mul_of_nonneg_left htot hK.le
    _ = K * D_m * ((1 : ℝ) / 2) ^ n := by ring

/-- Clause (vi)(b): the exact 3D discrete Newtonian potential `starPot3D K m x` tends to 0 as `norm3 x → ∞`
outside the excluded balls `dist3 x p < 2^n`. -/
lemma starPot3D_tendsto_zero {K m : ℝ} (hK : 0 < K) (hm : 0 < m) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ x : Pt3, R₀ ≤ norm3 x →
      (∀ n : ℕ, 1 ≤ n → ∀ p ∈ shellStars m n, (2 : ℝ) ^ n ≤ dist3 x p) →
        |starPot3D K m x| < ε := by
  rcases exists_shellMass_const hm with ⟨C, hC, hCm⟩
  rcases near_shellPotTerm_bound hK hm with ⟨N_near, D_m, hDm, hnear⟩
  intro ε hε
  -- Pick N_cut ≥ max N_near 2 so that both the outer tail and the single near shell are < ε / 3
  have hhalf : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun n : ℕ => K * D_m * ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) := by
    simpa using hhalf.const_mul (K * D_m)
  have h2 : Tendsto (fun n : ℕ => (16 / 7 : ℝ) * (2 * K * C) * ((1 : ℝ) / 8) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)).const_mul _
  rcases Filter.eventually_atTop.mp (h1.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))) with ⟨N_a, hNa⟩
  rcases Filter.eventually_atTop.mp (h2.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))) with ⟨N_b, hNb⟩
  let N_cut := max (max N_near 2) (max N_a N_b)
  -- Pick R₀ large enough that (a) inner shells ≤ 4KC * R₀^(-1/5) < ε/3 and (b) every near/outer shell has n ≥ N_cut
  let R_inner := ((12 * K * C / ε + 1) : ℝ) ^ 5
  let R₀ := max (max 1 R_inner) (4 * starR N_cut)
  refine ⟨R₀, fun x hx hexcl => ?_⟩
  have hx1 : 1 ≤ norm3 x := le_trans (le_trans (le_max_left 1 R_inner) (le_max_left _ _)) hx
  have hxpos : 0 < norm3 x := lt_of_lt_of_le zero_lt_one hx1
  have hx_inner : R_inner ≤ norm3 x := le_trans (le_trans (le_max_right 1 R_inner) (le_max_left _ _)) hx
  have hx_cut : 4 * starR N_cut ≤ norm3 x := le_trans (le_max_right _ _) hx
  -- starPot3D K m x = -(tsum ...), and tsum is nonnegative
  have hsum : Summable (fun n => shellPotTerm K m n x) := shellPotTerm_summable hK hm x
  have htsum_nn : 0 ≤ ∑' n : ℕ, shellPotTerm K m n x :=
    tsum_nonneg fun n => shellPotTerm_nonneg hK hm n x
  have habs_eq : |starPot3D K m x| = ∑' n : ℕ, shellPotTerm K m n x := by
    unfold starPot3D
    rw [abs_neg, abs_of_nonneg htsum_nn]
  rw [habs_eq]
  -- Partition ℕ into: (1) inner shells 4 * starR n ≤ norm3 x; (2) near shells starR n / 2 < norm3 x < 4 * starR n;
  -- (3) outer shells 2 * norm3 x ≤ starR n.
  -- Notice n = 0 has shellPotTerm = 0.
  -- Let M_out be the first n with 2 * norm3 x ≤ starR n (so all n ≥ M_out are outer shells, and M_out ≥ N_cut).
  have hRlim : Tendsto starR atTop atTop := by
    have : starR = fun n => ((2 : ℝ) ^ 15) ^ n := by ext n; unfold starR; rw [← pow_mul]
    rw [this]; exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hex_out : ∃ n : ℕ, 2 * norm3 x ≤ starR n := (Filter.tendsto_atTop.mp hRlim (2 * norm3 x)).exists
  classical
  obtain ⟨M_out, hM_out_ge, hM_out_min⟩ :
      ∃ M : ℕ, 2 * norm3 x ≤ starR M ∧ ∀ k < M, starR k < 2 * norm3 x :=
    ⟨Nat.find hex_out, Nat.find_spec hex_out, fun k hk => not_le.mp (Nat.find_min hex_out hk)⟩
  have hM_out_gt_cut : N_cut < M_out := by
    by_contra hle
    push Not at hle
    have : starR M_out ≤ starR N_cut := starR_mono hle
    linarith [starR_pos N_cut]
  -- Split tsum at M_out
  rw [← hsum.sum_add_tsum_nat_add M_out]
  -- (A) Outer tail: ∑' k, shellPotTerm (k + M_out) < ε / 3
  have hOuter : ∑' k : ℕ, shellPotTerm K m (k + M_out) x < ε / 3 := by
    have hgeom : Summable (fun k : ℕ => (2 * K * C) * ((1 : ℝ) / 8) ^ (k + M_out)) :=
      (summable_nat_add_iff M_out).mpr ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    have htail_sum : Summable (fun k : ℕ => shellPotTerm K m (k + M_out) x) :=
      (summable_nat_add_iff (f := fun n => shellPotTerm K m n x) M_out).mpr hsum
    have hle1 : ∑' k : ℕ, shellPotTerm K m (k + M_out) x ≤
        ∑' k : ℕ, (2 * K * C) * ((1 : ℝ) / 8) ^ (k + M_out) :=
      Summable.tsum_le_tsum (fun k => shellPotTerm_le_outer hK hm hCm
        (le_trans hM_out_ge (starR_mono (Nat.le_add_left M_out k)))) htail_sum hgeom
    have hsum_val : ∑' k : ℕ, (2 * K * C) * ((1 : ℝ) / 8) ^ (k + M_out) =
        (8 / 7 : ℝ) * (2 * K * C) * ((1 : ℝ) / 8) ^ M_out := by
      have hfac : ∀ k : ℕ, (2 * K * C) * ((1 : ℝ) / 8) ^ (k + M_out) =
          ((2 * K * C) * ((1 : ℝ) / 8) ^ M_out) * ((1 : ℝ) / 8) ^ k := by
        intro k; rw [pow_add]; ring
      simp_rw [hfac, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)]
      ring
    have hlt := hNb M_out (le_trans (le_trans (le_max_right N_a N_b) (le_max_right _ _)) (le_of_lt hM_out_gt_cut))
    rw [hsum_val] at hle1
    have hnn : 0 ≤ (2 * K * C) * ((1 : ℝ) / 8) ^ M_out := by positivity
    linarith
  -- (B) Finite prefix range M_out splits into Inner (4 * starR n ≤ norm3 x) and Near (norm3 x < 4 * starR n)
  let FinInner := (Finset.range M_out).filter fun n => 1 ≤ n ∧ 4 * starR n ≤ norm3 x
  let FinNear := (Finset.range M_out).filter fun n => 1 ≤ n ∧ norm3 x < 4 * starR n
  have hprefix : ∑ n ∈ Finset.range M_out, shellPotTerm K m n x =
      (∑ n ∈ FinInner, shellPotTerm K m n x) + (∑ n ∈ FinNear, shellPotTerm K m n x) := by
    have hdisj : Disjoint FinInner FinNear := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
    rw [← Finset.sum_union hdisj]
    symm
    apply Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    intro n hn hnu
    by_cases hn0 : n = 0
    · subst hn0; simp [shellPotTerm, shellStars_zero]
    · exfalso; apply hnu
      rw [Finset.mem_union]
      rcases le_or_gt (4 * starR n) (norm3 x) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hn, Nat.pos_of_ne_zero hn0, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hn, Nat.pos_of_ne_zero hn0, h⟩)
  -- (B1) Inner sum < ε / 3
  have hInner : ∑ n ∈ FinInner, shellPotTerm K m n x < ε / 3 := by
    by_cases hne : FinInner.Nonempty
    · let nmax := FinInner.max' hne
      have hmaxR : 4 * starR nmax ≤ norm3 x := (Finset.mem_filter.mp (Finset.max'_mem FinInner hne)).2.2
      have hsub : FinInner ⊆ Finset.range (nmax + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' FinInner k hk))
      have hle : ∑ n ∈ FinInner, shellPotTerm K m n x ≤
          4 * K * C * (norm3 x) ^ (-(1 : ℝ) / 5) := by
        have hWbound : starW nmax ≤ (norm3 x) ^ ((4 : ℝ) / 5) :=
          le_trans (starW_le_rpow_four_fifths nmax)
            (Real.rpow_le_rpow (starR_pos nmax).le (by linarith [starR_pos nmax]) (by norm_num))
        have hrew : (norm3 x) ^ ((4 : ℝ) / 5) / norm3 x = (norm3 x) ^ (-(1 : ℝ) / 5) := by
          nth_rw 2 [← Real.rpow_one (norm3 x)]
          rw [← Real.rpow_sub hxpos]
          norm_num
        calc ∑ n ∈ FinInner, shellPotTerm K m n x
            ≤ ∑ n ∈ FinInner, (2 * K * C * starW n / norm3 x) :=
              Finset.sum_le_sum fun n hn => shellPotTerm_le_inner hK hm hCm (Finset.mem_filter.mp hn).2.2
          _ ≤ ∑ n ∈ Finset.range (nmax + 1), (2 * K * C * starW n / norm3 x) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
                div_nonneg (mul_nonneg (by positivity) (starW_pos k).le) hxpos.le
          _ = (2 * K * C / norm3 x) * ∑ n ∈ Finset.range (nmax + 1), starW n := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
          _ ≤ (2 * K * C / norm3 x) * (2 * starW nmax) :=
              mul_le_mul_of_nonneg_left (sum_starW_le_two nmax) (by positivity)
          _ = 4 * K * C * (starW nmax / norm3 x) := by ring
          _ ≤ 4 * K * C * ((norm3 x) ^ ((4 : ℝ) / 5) / norm3 x) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hWbound hxpos.le) (by positivity)
          _ = 4 * K * C * (norm3 x) ^ (-(1 : ℝ) / 5) := by rw [hrew]
      have hrpow_lt : 4 * K * C * (norm3 x) ^ (-(1 : ℝ) / 5) < ε / 3 := by
        have hbase : 12 * K * C / ε + 1 ≤ (norm3 x) ^ ((1 : ℝ) / 5) := by
          have h5 : (12 * K * C / ε + 1) ^ 5 ≤ norm3 x := hx_inner
          have hp : (12 * K * C / ε + 1) = ((12 * K * C / ε + 1) ^ 5) ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          rw [hp]
          exact Real.rpow_le_rpow (by positivity) h5 (by norm_num)
        have hgt : 12 * K * C / ε < (norm3 x) ^ ((1 : ℝ) / 5) := by linarith
        have hpos5 : 0 < (norm3 x) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hxpos _
        have hneg : (norm3 x) ^ (-(1 : ℝ) / 5) = ((norm3 x) ^ ((1 : ℝ) / 5))⁻¹ := by
          rw [show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by ring, Real.rpow_neg hxpos.le]
        rw [hneg, ← div_eq_mul_inv, div_lt_iff₀ hpos5]
        have hmul := (div_lt_iff₀ hε).mp hgt
        linarith
      exact lt_of_le_of_lt hle hrpow_lt
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]; linarith
  -- (B2) Near sum: FinNear has at most 1 element, and if present its term is < ε / 3!
  have hNear : ∑ n ∈ FinNear, shellPotTerm K m n x < ε / 3 := by
    by_cases hne : FinNear.Nonempty
    · rcases hne with ⟨n₀, hn₀⟩
      have huniq : FinNear = {n₀} := by
        ext k
        simp only [Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hkne
          have hk_lt : k < M_out := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have hn0_lt : n₀ < M_out := Finset.mem_range.mp (Finset.mem_filter.mp hn₀).1
          have hk_hi : starR k < 2 * norm3 x := hM_out_min k hk_lt
          have hn0_hi : starR n₀ < 2 * norm3 x := hM_out_min n₀ hn0_lt
          have hk_lo : norm3 x < 4 * starR k := (Finset.mem_filter.mp hk).2.2
          have hn0_lo : norm3 x < 4 * starR n₀ := (Finset.mem_filter.mp hn₀).2.2
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have : starR (k + 1) ≤ starR n₀ := starR_mono hlt
            rw [starR_succ] at this
            linarith [starR_pos k]
          · have : starR (n₀ + 1) ≤ starR k := starR_mono hgt
            rw [starR_succ] at this
            linarith [starR_pos n₀]
        · rintro rfl; exact hn₀
      rw [huniq, Finset.sum_singleton]
      have hn0_lt : n₀ < M_out := Finset.mem_range.mp (Finset.mem_filter.mp hn₀).1
      have hn0_hi : starR n₀ < 2 * norm3 x := hM_out_min n₀ hn0_lt
      have hn0_lo : norm3 x < 4 * starR n₀ := (Finset.mem_filter.mp hn₀).2.2
      have hn0_ge_cut : N_cut ≤ n₀ := by
        by_contra hlt
        push Not at hlt
        have : starR n₀ ≤ starR N_cut := starR_mono (le_of_lt hlt)
        linarith
      have hbd := hnear n₀ (le_trans (le_trans (le_max_left N_near 2) (le_max_left _ _)) hn0_ge_cut)
        x (by linarith) (hexcl n₀ (Finset.mem_filter.mp hn₀).2.1)
      have hlt := hNa n₀ (le_trans (le_trans (le_max_left N_a N_b) (le_max_right _ _)) hn0_ge_cut)
      exact lt_of_le_of_lt hbd hlt
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]; linarith
  rw [hprefix]
  linarith

/-! ## 8. Main theorem -/

theorem eqStars143 : EqStars143 := by
  intro K m hK hm
  refine ⟨fun n₁ n₂ hne => shellStars_disjoint hm hne,
          tendsto_starCumMass_atTop hm,
          fun n hn p hp q hq hne => shellStars_sep hm hn hp hq hne,
          tendsto_starA_div_starH hm,
          tendsto_starA_div_starR,
          cubeA_lower_bounds hm,
          ⟨tendsto_starB_div_starR,
           fun n hn x hxlo hxhi k hk p hp =>
             other_shell_not_mem_cube hm (by omega) (starB_pos n).le
               (starB_le_eighth_starR hn) hxlo hxhi hk hp,
           fun x hx => cubeB_mean_tendsto_zero hm x hx⟩,
          ⟨fun x _ => shellPotTerm_summable hK hm x,
           starPot3D_tendsto_zero hK hm⟩,
          starGaussPot_tendsto hK hm⟩

end Einstein1917.Kosmologie
