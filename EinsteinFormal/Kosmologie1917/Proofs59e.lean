import EinsteinFormal.Kosmologie1917.Statements59e
import EinsteinFormal.Kosmologie1917.Proofs59c

/-!
# Proofs: *Kosmologische Betrachtungen* (1917), § 1, pp. 142–143, leg 59e — Continuous Averaging-Scale Regimes

Proves `eqStarsScaleRegimes` and `eqStarsCriticalScaleBoundary` of `Einstein1917.Kosmologie.Statements59e`,
reusing the discrete lattice and shell-counting lemmas from `Proofs59c`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1917.Kosmologie

open Filter Topology

/-! ## 1. Analytic asymptotics of `starScale β n` vs `starH m n`, `starW n`, and `starR n` -/

private lemma starScale_pos (β : ℝ) (n : ℕ) : 0 < starScale β n := by
  unfold starScale
  exact Real.rpow_pos_of_pos (starR_pos n) β

private lemma starScale_four_fifths (n : ℕ) : starScale ((4 : ℝ) / 5) n = starW n := by
  unfold starScale starR starW
  rw [← Real.rpow_natCast (2 : ℝ) (15 * n), ← Real.rpow_mul (by norm_num)]
  have hexp : ((15 * n : ℕ) : ℝ) * ((4 : ℝ) / 5) = ((12 * n : ℕ) : ℝ) := by
    push_cast; ring
  rw [hexp, Real.rpow_natCast]

private lemma starScale_eq_pow (β : ℝ) (n : ℕ) :
    starScale β n = ((2 : ℝ) ^ (15 * β)) ^ n := by
  unfold starScale starR
  rw [← Real.rpow_natCast (2 : ℝ) (15 * n), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ (15 * β)) n, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

private lemma starScale_div_starH {m : ℝ} (hm : 0 < m) (β : ℝ) (n : ℕ) :
    starScale β n / starH m n = m ^ (-((1 : ℝ) / 3)) * ((2 : ℝ) ^ (15 * β - 10)) ^ n := by
  rw [starScale_eq_pow]
  unfold starH
  have h10 : ((2 : ℝ) ^ (10 * n)) = ((2 : ℝ) ^ (10 : ℝ)) ^ n := by
    rw [pow_mul]; norm_num
  have hp : ((2 : ℝ) ^ (15 * β)) ^ n / ((2 : ℝ) ^ (10 : ℝ)) ^ n = ((2 : ℝ) ^ (15 * β - 10)) ^ n := by
    rw [← div_pow, ← Real.rpow_sub (by norm_num)]
  have hmneg : m ^ (-((1 : ℝ) / 3)) = (m ^ ((1 : ℝ) / 3))⁻¹ := Real.rpow_neg hm.le _
  calc ((2 : ℝ) ^ (15 * β)) ^ n / (m ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (10 * n))
      = (m ^ ((1 : ℝ) / 3))⁻¹ * (((2 : ℝ) ^ (15 * β)) ^ n / (2 : ℝ) ^ (10 * n)) := by ring
    _ = m ^ (-((1 : ℝ) / 3)) * (((2 : ℝ) ^ (15 * β)) ^ n / ((2 : ℝ) ^ (10 : ℝ)) ^ n) := by
        rw [hmneg, h10]
    _ = m ^ (-((1 : ℝ) / 3)) * ((2 : ℝ) ^ (15 * β - 10)) ^ n := by rw [hp]

private lemma starScale_div_starR (β : ℝ) (n : ℕ) :
    starScale β n / starR n = ((2 : ℝ) ^ (15 * (β - 1))) ^ n := by
  rw [starScale_eq_pow]
  unfold starR
  have h15 : ((2 : ℝ) ^ (15 * n)) = ((2 : ℝ) ^ (15 : ℝ)) ^ n := by
    rw [pow_mul]; norm_num
  rw [h15, ← div_pow, ← Real.rpow_sub (by norm_num)]
  congr 2; ring

private lemma starScale_div_starW (β : ℝ) (n : ℕ) :
    starScale β n / starW n = ((2 : ℝ) ^ (15 * β - 12)) ^ n := by
  rw [starScale_eq_pow]
  unfold starW
  have h12 : ((2 : ℝ) ^ (12 * n)) = ((2 : ℝ) ^ (12 : ℝ)) ^ n := by
    rw [pow_mul]; norm_num
  rw [h12, ← div_pow, ← Real.rpow_sub (by norm_num)]

private lemma starW_div_starScale (β : ℝ) (n : ℕ) :
    starW n / starScale β n = (starR n) ^ ((4 : ℝ) / 5 - β) := by
  rw [← starScale_four_fifths n]
  unfold starScale
  rw [← Real.rpow_sub (starR_pos n)]

private lemma tendsto_starScale_div_starH {m : ℝ} (hm : 0 < m) {β : ℝ} (hβ : 2 / 3 < β) :
    Tendsto (fun n => starScale β n / starH m n) atTop atTop := by
  have heq : (fun n => starScale β n / starH m n) =
      fun n => m ^ (-((1 : ℝ) / 3)) * ((2 : ℝ) ^ (15 * β - 10)) ^ n := funext (starScale_div_starH hm β)
  rw [heq]
  have hbase : 1 < (2 : ℝ) ^ (15 * β - 10) := Real.one_lt_rpow (by norm_num) (by linarith)
  exact Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hm _) (tendsto_pow_atTop_atTop_of_one_lt hbase)

private lemma tendsto_starScale_div_starR {β : ℝ} (hβ : β < 1) :
    Tendsto (fun n => starScale β n / starR n) atTop (𝓝 0) := by
  have heq : (fun n => starScale β n / starR n) = fun n => ((2 : ℝ) ^ (15 * (β - 1))) ^ n :=
    funext (starScale_div_starR β)
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

private lemma tendsto_starScale_div_starW_zero {β : ℝ} (hβ : β < 4 / 5) :
    Tendsto (fun n => starScale β n / starW n) atTop (𝓝 0) := by
  have heq : (fun n => starScale β n / starW n) = fun n => ((2 : ℝ) ^ (15 * β - 12)) ^ n :=
    funext (starScale_div_starW β)
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

private lemma tendsto_starScale_div_starW_top {β : ℝ} (hβ : 4 / 5 < β) :
    Tendsto (fun n => starScale β n / starW n) atTop atTop := by
  have heq : (fun n => starScale β n / starW n) = fun n => ((2 : ℝ) ^ (15 * β - 12)) ^ n :=
    funext (starScale_div_starW β)
  rw [heq]
  exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) (by linarith))

private lemma tendsto_starW_div_starR : Tendsto (fun n => starW n / starR n) atTop (𝓝 0) := by
  have heq : (fun n => starW n / starR n) = fun n => ((1 : ℝ) / 8) ^ n := funext starW_div_starR
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma tendsto_starH_div_starW {m : ℝ} (_hm : 0 < m) :
    Tendsto (fun n => starH m n / starW n) atTop (𝓝 0) := by
  have heq : (fun n => starH m n / starW n) = fun n => m ^ ((1 : ℝ) / 3) * ((1 : ℝ) / 4) ^ n := by
    funext n
    unfold starH starW
    have h12 : (2 : ℝ) ^ (12 * n) = (4 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) := by
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [h4, ← pow_add]; congr 1; ring
    rw [h12, mul_div_mul_right _ _ (by positivity), div_eq_mul_one_div]
    congr 1
    rw [div_pow, one_pow]
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (m ^ ((1 : ℝ) / 3))

/-! ## 2. General sub-thickness and super-thickness estimates -/

private lemma subthickness_bounds {m : ℝ} (hm : 0 < m) {n : ℕ} (hn1 : 1 ≤ n) {a : ℝ}
    (ha_pos : 0 < a) (haH : starH m n ≤ a) (haW : a ≤ starW n / 4)
    {x : Pt3} (hx : inMiddleShell n x) :
    (1 - starH m n / a) ^ 3 ≤ normedCubeMean m n x a ∧
    normedCubeMean m n x a ≤ (1 + 3 * starW n / (4 * starR n)) ^ 2 * (1 + starH m n / a) ^ 3 := by
  let h := starH m n
  let R := starR n
  let W := starW n
  have hh : 0 < h := starH_pos hm n
  have hR : 0 < R := starR_pos n
  have hW : 0 < W := starW_pos n
  -- Lower bound on card via the interior integer box I
  let I : Fin 3 → Finset ℤ := fun i => Finset.Icc ⌈(x i - a / 2) / h⌉ ⌊(x i + a / 2) / h⌋
  let L : Finset (Fin 3 → ℤ) := Fintype.piFinset I
  have hmap : L.image (latPt h) ⊆ cubeStars m n x a := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    rw [Fintype.mem_piFinset] at hk
    have hpc : latPt h k ∈ cube3 x a := by
      intro i
      have hi := Finset.mem_Icc.mp (hk i)
      have hlo : x i - a / 2 ≤ (k i : ℝ) * h :=
        (div_le_iff₀ hh).mp (le_trans (Int.le_ceil _) (by exact_mod_cast hi.1))
      have hhi : (k i : ℝ) * h ≤ x i + a / 2 :=
        (le_div_iff₀ hh).mp (le_trans (by exact_mod_cast hi.2) (Int.floor_le _))
      rw [abs_le]; simp only [latPt]; constructor <;> linarith
    have hd : dist3 (latPt h k) x ≤ a := dist3_le_of_cube ha_pos.le hpc
    have hnorm := abs_le.mp (abs_norm3_sub_le_dist3 (latPt h k) x)
    exact Finset.mem_filter.mpr
      ⟨(mem_shellStars_iff hm hn1 _).mpr ⟨k, rfl, by linarith [hx.1], by linarith [hx.2]⟩, hpc⟩
  have hcard_ge : (a / h - 1) ^ 3 ≤ ((cubeStars m n x a).card : ℝ) := by
    have hcard_le : (L.card : ℝ) ≤ ((cubeStars m n x a).card : ℝ) := by
      have h1 := Finset.card_le_card hmap
      rw [Finset.card_image_of_injective _ (latPt_injective hh)] at h1
      exact_mod_cast h1
    have hI : ∀ i : Fin 3, a / h - 1 ≤ ((I i).card : ℝ) := by
      intro i
      have := card_Icc_int_ge (div_le_div_of_nonneg_right (by linarith : x i - a / 2 ≤ x i + a / 2) hh.le)
      have hlen : (x i + a / 2) / h - (x i - a / 2) / h = a / h := by ring
      linarith
    rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_three] at hcard_le
    have hp : 0 ≤ a / h - 1 := sub_nonneg.mpr ((one_le_div hh).mpr haH)
    have h0 := hI 0; have h1 := hI 1; have h2 := hI 2
    have h01 : (a / h - 1) ^ 2 ≤ ((I 0).card : ℝ) * ((I 1).card : ℝ) := by
      nlinarith [mul_le_mul h0 h1 hp (le_trans hp h0)]
    exact le_trans (by
      calc (a / h - 1) ^ 3 = (a / h - 1) ^ 2 * (a / h - 1) := by ring
        _ ≤ ((I 0).card : ℝ) * ((I 1).card : ℝ) * ((I 2).card : ℝ) :=
            mul_le_mul h01 h2 hp (by positivity)) hcard_le
  -- Upper bound on card via projection into shellIdx m n
  have hcard_le : ((cubeStars m n x a).card : ℝ) ≤ (a / h + 1) ^ 3 := by
    let S : Finset (Fin 3 → ℤ) :=
      (shellIdx m n).filter fun k => ∀ i : Fin 3, |(k i : ℝ) * h - x i| ≤ a / 2
    have hcard_eq : (cubeStars m n x a).card = S.card := by
      have himg : cubeStars m n x a = S.image (latPt h) := by
        ext p
        simp only [cubeStars, S, shellStars, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hc⟩; exact ⟨k, ⟨hk, hc⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hc⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hc⟩
      rw [himg, Finset.card_image_of_injective _ (latPt_injective hh)]
    rw [hcard_eq]
    have hc := card_cube_int_le (S := S) (x := x) (h := h) (D := a / 2) hh (by linarith)
      (fun k hk i => (Finset.mem_filter.mp hk).2 i)
    have h2D : 2 * (a / 2) / h + 1 = a / h + 1 := by ring
    rwa [h2D] at hc
  -- Convert card bounds to normedCubeMean
  have hcube := starH_cube hm n
  have hxR : R ≤ norm3 x := by linarith [hx.1, hW]
  have hxsq_lo : R ^ 2 ≤ norm3 x ^ 2 := by nlinarith [hxR, hR, norm3_nonneg x]
  have hxsq_hi : norm3 x ^ 2 ≤ (R + 3 * W / 4) ^ 2 := by
    have : 0 ≤ R + 3 * W / 4 := by linarith
    nlinarith [hx.2, norm3_nonneg x]
  have hmean_lo : (1 - h / a) ^ 3 ≤ normedCubeMean m n x a := by
    have h1 : (1 - h / a) ^ 3 = m * (a / h - 1) ^ 3 / a ^ 3 * R ^ 2 := by
      have : h ^ 3 = m * R ^ 2 := hcube
      have hdiv : 1 - h / a = h * (a / h - 1) / a := by field_simp [ha_pos.ne', hh.ne']
      rw [hdiv, div_pow, mul_pow, this]
      field_simp [ha_pos.ne', hR.ne']
    have h2 : m * (a / h - 1) ^ 3 / a ^ 3 * R ^ 2 ≤ m * ((cubeStars m n x a).card : ℝ) / a ^ 3 * R ^ 2 := by
      gcongr
    have h3 : m * ((cubeStars m n x a).card : ℝ) / a ^ 3 * R ^ 2 ≤
        norm3 x ^ 2 * (m * ((cubeStars m n x a).card : ℝ) / a ^ 3) := by
      have hc0 : 0 ≤ m * ((cubeStars m n x a).card : ℝ) / a ^ 3 := by positivity
      calc m * ((cubeStars m n x a).card : ℝ) / a ^ 3 * R ^ 2
          = R ^ 2 * (m * ((cubeStars m n x a).card : ℝ) / a ^ 3) := by ring
        _ ≤ norm3 x ^ 2 * (m * ((cubeStars m n x a).card : ℝ) / a ^ 3) :=
            mul_le_mul_of_nonneg_right hxsq_lo hc0
    unfold normedCubeMean cubeMean
    linarith [h1, h2, h3]
  have hmean_hi : normedCubeMean m n x a ≤ (1 + 3 * W / (4 * R)) ^ 2 * (1 + h / a) ^ 3 := by
    have hfrac : (R + 3 * W / 4) ^ 2 / R ^ 2 = (1 + 3 * W / (4 * R)) ^ 2 := by
      field_simp [hR.ne']
    have h2 : m * ((cubeStars m n x a).card : ℝ) / a ^ 3 ≤ m * (a / h + 1) ^ 3 / a ^ 3 := by gcongr
    have h3 : m * (a / h + 1) ^ 3 / a ^ 3 = (1 + h / a) ^ 3 / R ^ 2 := by
      have : h ^ 3 = m * R ^ 2 := hcube
      have hdiv : 1 + h / a = h * (a / h + 1) / a := by field_simp [ha_pos.ne', hh.ne']
      rw [hdiv, div_pow, mul_pow, this]
      field_simp [ha_pos.ne', hR.ne']
    unfold normedCubeMean cubeMean
    have hnn : 0 ≤ m * ((cubeStars m n x a).card : ℝ) / a ^ 3 := by positivity
    calc norm3 x ^ 2 * (m * ((cubeStars m n x a).card : ℝ) / a ^ 3)
        ≤ (R + 3 * W / 4) ^ 2 * (m * (a / h + 1) ^ 3 / a ^ 3) :=
          mul_le_mul hxsq_hi h2 hnn (by positivity)
      _ = (R + 3 * W / 4) ^ 2 * ((1 + h / a) ^ 3 / R ^ 2) := by rw [h3]
      _ = ((R + 3 * W / 4) ^ 2 / R ^ 2) * (1 + h / a) ^ 3 := by ring
      _ = (1 + 3 * W / (4 * R)) ^ 2 * (1 + h / a) ^ 3 := by rw [hfrac]
  exact ⟨hmean_lo, hmean_hi⟩

private lemma superthickness_bound {m : ℝ} (hm : 0 < m) {n : ℕ} (hn1 : 1 ≤ n) {a : ℝ}
    (ha_pos : 0 < a) (hhW : starH m n ≤ starW n) (hWa : starW n ≤ a) (haR : a ≤ starR n / 2)
    {x : Pt3} (hx : inMiddleShell n x) :
    0 ≤ normedCubeMean m n x a ∧ normedCubeMean m n x a ≤ 112 * (starW n / a) := by
  let h := starH m n
  let R := starR n
  let W := starW n
  have hh : 0 < h := starH_pos hm n
  have hR : 0 < R := starR_pos n
  have hW : 0 < W := starW_pos n
  have hWR : W ≤ R := starW_le_starR n
  have hnn : 0 ≤ normedCubeMean m n x a := by
    unfold normedCubeMean cubeMean; positivity
  refine ⟨hnn, ?_⟩
  rcases exists_coord_ge_half_norm3 x with ⟨i₀, hi₀⟩
  have hiR : R / 2 ≤ |x i₀| := le_trans (by linarith [hx.1, hW]) hi₀
  let s : ℝ := if 0 ≤ x i₀ then 1 else -1
  have hs : s = 1 ∨ s = -1 := by by_cases h0 : 0 ≤ x i₀ <;> simp [s, h0]
  have hxs : R / 2 ≤ s * x i₀ := by
    by_cases h0 : 0 ≤ x i₀
    · simp only [s, h0, ↓reduceIte, one_mul]; rwa [abs_of_nonneg h0] at hiR
    · simp only [s, h0, ↓reduceIte]; rw [abs_of_neg (lt_of_not_ge h0)] at hiR; linarith
  let S : Finset (Fin 3 → ℤ) :=
    (shellIdx m n).filter fun k => ∀ i : Fin 3, |(k i : ℝ) * h - x i| ≤ a / 2
  have hcard_eq : (cubeStars m n x a).card = S.card := by
    have himg : cubeStars m n x a = S.image (latPt h) := by
      ext p
      simp only [cubeStars, S, shellStars, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hc⟩; exact ⟨k, ⟨hk, hc⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hc⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hc⟩
    rw [himg, Finset.card_image_of_injective _ (latPt_injective hh)]
  have hScard := card_shell_cone_le (S := S) (x := x) (h := h) (R := R) (W := W)
    (c := R / 4) (D := a / 2) (s := s) (i₀ := i₀)
    hh hR hW hWR (by linarith) (by linarith) hs
    (fun k hk => (mem_shellIdx_iff hm hn1 k).mp (Finset.mem_filter.mp hk).1)
    (fun k hk => by
      have hbox0 := abs_le.mp ((Finset.mem_filter.mp hk).2 i₀)
      rcases hs with h1 | h1 <;> rw [h1] at hxs ⊢ <;> linarith)
    (fun k hk j _ => (Finset.mem_filter.mp hk).2 j)
  have hh_a : h ≤ a := le_trans hhW hWa
  have h1 : 2 * (a / 2) / h + 1 ≤ 2 * a / h := by
    have : 2 * (a / 2) / h = a / h := by ring
    rw [this, div_add_one hh.ne', div_le_div_iff_of_pos_right hh]; linarith
  have h2 : 3 * R * W / (2 * (R / 4) * h) + 1 ≤ 7 * W / h := by
    have hsimp : 3 * R * W / (2 * (R / 4) * h) = 6 * W / h := by field_simp [hR.ne', hh.ne']; ring
    rw [hsimp, div_add_one hh.ne', div_le_div_iff_of_pos_right hh]; linarith
  have hcard_bound : (S.card : ℝ) ≤ 28 * a ^ 2 * W / (m * R ^ 2) := by
    have hsq : (2 * (a / 2) / h + 1) ^ 2 ≤ (2 * a / h) ^ 2 := by
      have : 0 ≤ 2 * (a / 2) / h + 1 := by positivity
      nlinarith
    have hmul : (2 * (a / 2) / h + 1) ^ 2 * (3 * R * W / (2 * (R / 4) * h) + 1) ≤
        (2 * a / h) ^ 2 * (7 * W / h) :=
      mul_le_mul hsq h2 (by positivity) (by positivity)
    have hrhs : (2 * a / h) ^ 2 * (7 * W / h) = 28 * a ^ 2 * W / (m * R ^ 2) := by
      have hc : h ^ 3 = m * R ^ 2 := starH_cube hm n
      have heq : (2 * a / h) ^ 2 * (7 * W / h) = 28 * a ^ 2 * W / h ^ 3 := by ring
      rw [heq, hc]
    exact le_trans hScard (le_trans hmul hrhs.le)
  have hnorm_sq : norm3 x ^ 2 ≤ 4 * R ^ 2 := by
    have hx_le : norm3 x ≤ 2 * R := by linarith [hx.2, hWR]
    nlinarith [norm3_nonneg x]
  unfold normedCubeMean cubeMean
  rw [hcard_eq]
  have hmean_bound : m * (S.card : ℝ) / a ^ 3 ≤ 28 * W / (R ^ 2 * a) := by
    have hm_le : m * (S.card : ℝ) ≤ m * (28 * a ^ 2 * W / (m * R ^ 2)) :=
      mul_le_mul_of_nonneg_left hcard_bound hm.le
    have hd_le : m * (S.card : ℝ) / a ^ 3 ≤ m * (28 * a ^ 2 * W / (m * R ^ 2)) / a ^ 3 :=
      div_le_div_of_nonneg_right hm_le (by positivity)
    have hsimp : m * (28 * a ^ 2 * W / (m * R ^ 2)) / a ^ 3 = 28 * W / (R ^ 2 * a) := by
      field_simp [hm.ne', hR.ne', ha_pos.ne']
    linarith
  have hm_nn : 0 ≤ m * (S.card : ℝ) / a ^ 3 :=
    div_nonneg (mul_nonneg hm.le (Nat.cast_nonneg _)) (pow_nonneg ha_pos.le 3)
  calc norm3 x ^ 2 * (m * (S.card : ℝ) / a ^ 3)
      ≤ (4 * R ^ 2) * (28 * W / (R ^ 2 * a)) := mul_le_mul hnorm_sq hmean_bound hm_nn (by positivity)
    _ = 112 * (W / a) := by field_simp [hR.ne', ha_pos.ne']; ring

/-! ## 3. Critical boundary `β = 4/5` geometric box helpers -/

private lemma box_in_shellStars {m : ℝ} (hm : 0 < m) {n : ℕ} (hn1 : 1 ≤ n)
    {lo hi : ℝ} (hloR : starR n ≤ lo) (hhiW : hi ≤ starR n + starW n - starW n ^ 2 / starR n)
    {p : Pt3} (hp0 : lo ≤ p 0 ∧ p 0 ≤ hi) (hp1 : |p 1| ≤ starW n / 2) (hp2 : |p 2| ≤ starW n / 2)
    (hlat : ∃ k : Fin 3 → ℤ, latPt (starH m n) k = p) :
    p ∈ shellStars m n := by
  let R := starR n
  let W := starW n
  have hR : 0 < R := starR_pos n
  have hW : 0 < W := starW_pos n
  have hWR : W ≤ R := starW_le_starR n
  rcases hlat with ⟨k, rfl⟩
  refine (mem_shellStars_iff hm hn1 _).mpr ⟨k, rfl, ?_, ?_⟩
  · have hlo : R ≤ latPt (starH m n) k 0 := le_trans hloR hp0.1
    have hsq : R ^ 2 ≤ norm3 (latPt (starH m n) k) ^ 2 := by
      rw [norm3_sq_expand]
      have h0 : R ^ 2 ≤ (latPt (starH m n) k 0) ^ 2 := by nlinarith [hR]
      linarith [sq_nonneg (latPt (starH m n) k 1), sq_nonneg (latPt (starH m n) k 2)]
    exact le_of_sq_le_sq hsq (norm3_nonneg _)
  · have hhi_pos : 0 ≤ R + W - W ^ 2 / R := by
      have : W ^ 2 / R ≤ W := by
        rw [div_le_iff₀ hR]; nlinarith
      linarith
    have h0sq : latPt (starH m n) k 0 ^ 2 ≤ (R + W - W ^ 2 / R) ^ 2 := by
      have h0a : 0 ≤ latPt (starH m n) k 0 := le_trans hR.le (le_trans hloR hp0.1)
      have h0b : latPt (starH m n) k 0 ≤ R + W - W ^ 2 / R := le_trans hp0.2 hhiW
      nlinarith
    have h1sq : latPt (starH m n) k 1 ^ 2 ≤ (W / 2) ^ 2 := by
      have := abs_le.mp hp1; nlinarith
    have h2sq : latPt (starH m n) k 2 ^ 2 ≤ (W / 2) ^ 2 := by
      have := abs_le.mp hp2; nlinarith
    have hgap : (R + W - W ^ 2 / R) ^ 2 + (W / 2) ^ 2 + (W / 2) ^ 2 ≤ (R + W) ^ 2 := by
      have hrew : (R + W) ^ 2 - ((R + W - W ^ 2 / R) ^ 2 + (W / 2) ^ 2 + (W / 2) ^ 2) =
          W ^ 2 * ((3 : ℝ) / 2 + 2 * (W / R) - (W / R) ^ 2) := by
        field_simp [hR.ne']; ring
      have hWR' : W / R ≤ 1 := (div_le_one hR).mpr hWR
      have hWR0 : 0 ≤ W / R := by positivity
      have hpos_fac : 0 ≤ (3 : ℝ) / 2 + 2 * (W / R) - (W / R) ^ 2 := by nlinarith
      have : 0 ≤ W ^ 2 * ((3 : ℝ) / 2 + 2 * (W / R) - (W / R) ^ 2) := by positivity
      linarith
    have hsq : norm3 (latPt (starH m n) k) ^ 2 ≤ (R + W) ^ 2 := by
      rw [norm3_sq_expand]; linarith
    exact le_of_sq_le_sq hsq (by positivity)

private lemma critMidCenter_norm (n : ℕ) :
    norm3 (critMidCenter n) = starR n + starW n / 2 := by
  have hpos : 0 ≤ starR n + starW n / 2 := by linarith [starR_pos n, starW_pos n]
  dsimp only [critMidCenter, norm3]
  rw [Fin.sum_univ_three]
  have hsq : (![starR n + starW n / 2, 0, 0] 0) ^ 2 +
      (![starR n + starW n / 2, 0, 0] 1) ^ 2 +
      (![starR n + starW n / 2, 0, 0] 2) ^ 2 = (starR n + starW n / 2) ^ 2 := by
    change (starR n + starW n / 2) ^ 2 + 0 ^ 2 + 0 ^ 2 = (starR n + starW n / 2) ^ 2
    ring
  rw [hsq]
  exact Real.sqrt_sq hpos

private lemma critOuterCenter_norm (n : ℕ) :
    norm3 (critOuterCenter n) = starR n + 3 * starW n / 4 := by
  have hpos : 0 ≤ starR n + 3 * starW n / 4 := by linarith [starR_pos n, starW_pos n]
  dsimp only [critOuterCenter, norm3]
  rw [Fin.sum_univ_three]
  have hsq : (![starR n + 3 * starW n / 4, 0, 0] 0) ^ 2 +
      (![starR n + 3 * starW n / 4, 0, 0] 1) ^ 2 +
      (![starR n + 3 * starW n / 4, 0, 0] 2) ^ 2 = (starR n + 3 * starW n / 4) ^ 2 := by
    change (starR n + 3 * starW n / 4) ^ 2 + 0 ^ 2 + 0 ^ 2 = (starR n + 3 * starW n / 4) ^ 2
    ring
  rw [hsq]
  exact Real.sqrt_sq hpos

private lemma tendsto_critMidCenter {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n => normedCubeMean m n (critMidCenter n) (starScale ((4 : ℝ) / 5) n)) atTop (𝓝 1) := by
  have heq : (fun n => normedCubeMean m n (critMidCenter n) (starScale ((4 : ℝ) / 5) n)) =
      fun n => normedCubeMean m n (critMidCenter n) (starW n) := by
    funext n; rw [starScale_four_fifths]
  rw [heq]
  have hlo : ∀ᶠ n : ℕ in atTop,
      (1 - starW n / starR n - starH m n / starW n) * (1 - starH m n / starW n) ^ 2 ≤
        normedCubeMean m n (critMidCenter n) (starW n) := by
    rcases Filter.eventually_atTop.mp ((tendsto_starH_div_starW hm).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))) with ⟨N₁, hN₁⟩
    refine Filter.eventually_atTop.mpr ⟨max N₁ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hhW : starH m n / starW n < 1 / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
    let h := starH m n; let R := starR n; let W := starW n
    have hh : 0 < h := starH_pos hm n
    have hR : 0 < R := starR_pos n
    have hW : 0 < W := starW_pos n
    have hWR : W / R ≤ 1 / 8 := by
      rw [starW_div_starR n]
      calc ((1 : ℝ) / 8) ^ n ≤ ((1 : ℝ) / 8) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn1
        _ = 1 / 8 := pow_one _
    have hW_pos_rem : W ^ 2 / R ≤ W / 8 := by
      have h1 : W / R * W ≤ (1 / 8) * W := mul_le_mul_of_nonneg_right hWR hW.le
      calc W ^ 2 / R = (W / R) * W := by ring
        _ ≤ (1 / 8) * W := h1
        _ = W / 8 := by ring
    let hi := R + W - W ^ 2 / R
    have hle_lohi : R ≤ hi := by linarith
    let I₀ : Finset ℤ := Finset.Icc ⌈R / h⌉ ⌊hi / h⌋
    let I₁ : Finset ℤ := Finset.Icc ⌈-(W / 2) / h⌉ ⌊(W / 2) / h⌋
    let L : Finset (Fin 3 → ℤ) := Fintype.piFinset ![I₀, I₁, I₁]
    have hmap : L.image (latPt h) ⊆ cubeStars m n (critMidCenter n) W := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      rw [Fintype.mem_piFinset] at hk
      have hk0 : k 0 ∈ I₀ := hk 0
      have hk1 : k 1 ∈ I₁ := hk 1
      have hk2 : k 2 ∈ I₁ := hk 2
      rw [Finset.mem_Icc] at hk0 hk1 hk2
      have hp0_lo : R ≤ latPt h k 0 := (div_le_iff₀ hh).mp (le_trans (Int.le_ceil _) (by exact_mod_cast hk0.1))
      have hp0_hi : latPt h k 0 ≤ hi := (le_div_iff₀ hh).mp (le_trans (by exact_mod_cast hk0.2) (Int.floor_le _))
      have hp1 : |latPt h k 1| ≤ W / 2 := by
        rw [abs_le]
        exact ⟨(div_le_iff₀ hh).mp (le_trans (Int.le_ceil _) (by exact_mod_cast hk1.1)),
               (le_div_iff₀ hh).mp (le_trans (by exact_mod_cast hk1.2) (Int.floor_le _))⟩
      have hp2 : |latPt h k 2| ≤ W / 2 := by
        rw [abs_le]
        exact ⟨(div_le_iff₀ hh).mp (le_trans (Int.le_ceil _) (by exact_mod_cast hk2.1)),
               (le_div_iff₀ hh).mp (le_trans (by exact_mod_cast hk2.2) (Int.floor_le _))⟩
      have hshell := box_in_shellStars hm hn1 (le_rfl : R ≤ R) (le_rfl : hi ≤ R + W - W ^ 2 / R)
        ⟨hp0_lo, hp0_hi⟩ hp1 hp2 ⟨k, rfl⟩
      have hcube : latPt h k ∈ cube3 (critMidCenter n) W := by
        intro i; fin_cases i
        · change |latPt h k 0 - critMidCenter n 0| ≤ W / 2
          have hc0 : critMidCenter n 0 = R + W / 2 := rfl
          rw [hc0, abs_le]
          have hhi_le : hi ≤ R + W := by
            have : 0 ≤ W ^ 2 / R := by positivity
            dsimp only [hi]; linarith
          constructor <;> linarith
        · change |latPt h k 1 - critMidCenter n 1| ≤ W / 2
          have hc1 : critMidCenter n 1 = 0 := rfl
          rw [hc1, sub_zero]; exact hp1
        · change |latPt h k 2 - critMidCenter n 2| ≤ W / 2
          have hc2 : critMidCenter n 2 = 0 := rfl
          rw [hc2, sub_zero]; exact hp2
      exact Finset.mem_filter.mpr ⟨hshell, hcube⟩
    have hcard_ge : (L.card : ℝ) ≤ ((cubeStars m n (critMidCenter n) W).card : ℝ) := by
      have h1 := Finset.card_le_card hmap
      rw [Finset.card_image_of_injective _ (latPt_injective hh)] at h1
      exact_mod_cast h1
    have hI0 : (hi - R) / h - 1 ≤ (I₀.card : ℝ) := by
      have := card_Icc_int_ge (div_le_div_of_nonneg_right hle_lohi hh.le)
      have hlen : hi / h - R / h = (hi - R) / h := by ring
      linarith
    have hI1 : W / h - 1 ≤ (I₁.card : ℝ) := by
      have := card_Icc_int_ge (div_le_div_of_nonneg_right (by linarith : -(W / 2) ≤ W / 2) hh.le)
      have hlen : (W / 2) / h - (-(W / 2)) / h = W / h := by ring
      linarith
    have hp0 : 0 ≤ (hi - R) / h - 1 := by
      have h78 : (7 / 8 : ℝ) * W ≤ hi - R := by dsimp only [hi]; linarith
      have hh_lt : h < W / 2 := (div_lt_iff₀ hW).mp hhW |>.trans_eq (by ring)
      have : 1 ≤ (hi - R) / h := (one_le_div hh).mpr (by linarith)
      linarith
    have hL : ((hi - R) / h - 1) * (W / h - 1) ^ 2 ≤ (L.card : ℝ) := by
      have hL_eq : (L.card : ℝ) = (I₀.card : ℝ) * (I₁.card : ℝ) * (I₁.card : ℝ) := by
        dsimp only [L]
        rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_three]
        rfl
      rw [hL_eq]
      have hh_lt_W : h < W := (div_lt_one hW).mp (by linarith)
      have hp1 : 0 ≤ W / h - 1 := sub_nonneg.mpr ((one_le_div hh).mpr hh_lt_W.le)
      have hsq : (W / h - 1) ^ 2 ≤ (I₁.card : ℝ) * (I₁.card : ℝ) := by
        nlinarith [mul_le_mul hI1 hI1 hp1 (le_trans hp1 hI1)]
      calc ((hi - R) / h - 1) * (W / h - 1) ^ 2
          ≤ (I₀.card : ℝ) * ((I₁.card : ℝ) * (I₁.card : ℝ)) :=
            mul_le_mul hI0 hsq (sq_nonneg _) (Nat.cast_nonneg _)
        _ = (I₀.card : ℝ) * (I₁.card : ℝ) * (I₁.card : ℝ) := by ring
    have hbox_le := le_trans hL hcard_ge
    have hcube3 := starH_cube hm n
    have hnorm : R ≤ norm3 (critMidCenter n) := by rw [critMidCenter_norm]; linarith
    have hxsq : R ^ 2 ≤ norm3 (critMidCenter n) ^ 2 := by nlinarith [hR, norm3_nonneg (critMidCenter n)]
    have hrew : (1 - W / R - h / W) * (1 - h / W) ^ 2 =
        R ^ 2 * (m * (((hi - R) / h - 1) * (W / h - 1) ^ 2) / W ^ 3) := by
      have : h ^ 3 = m * R ^ 2 := hcube3
      have hhiR : hi - R = W - W ^ 2 / R := by dsimp only [hi]; ring
      rw [hhiR]
      have hf1 : 1 - W / R - h / W = h * ((W - W ^ 2 / R) / h - 1) / W := by
        field_simp [hR.ne', hW.ne', hh.ne']
      have hf2 : 1 - h / W = h * (W / h - 1) / W := by field_simp [hW.ne', hh.ne']
      rw [hf1, hf2, div_pow, mul_pow]
      field_simp [hW.ne', hm.ne', hR.ne']
      rw [this]
      ring
    unfold normedCubeMean cubeMean
    have hpos_m : 0 ≤ m * (((hi - R) / h - 1) * (W / h - 1) ^ 2) / W ^ 3 := by
      have hp0 : 0 ≤ (hi - R) / h - 1 := by
        have h78 : (7 / 8 : ℝ) * W ≤ hi - R := by dsimp only [hi]; linarith
        have : h < W / 2 := (div_lt_iff₀ hW).mp hhW |>.trans_eq (by ring)
        have : 1 ≤ (hi - R) / h := (one_le_div hh).mpr (by linarith)
        linarith
      exact div_nonneg (mul_nonneg hm.le (mul_nonneg hp0 (sq_nonneg _))) (by positivity)
    calc (1 - W / R - h / W) * (1 - h / W) ^ 2
        = R ^ 2 * (m * (((hi - R) / h - 1) * (W / h - 1) ^ 2) / W ^ 3) := hrew
      _ ≤ norm3 (critMidCenter n) ^ 2 * (m * ((cubeStars m n (critMidCenter n) W).card : ℝ) / W ^ 3) := by
          apply mul_le_mul hxsq _ hpos_m (sq_nonneg _)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbox_le hm.le) (by positivity)
  have hhi : ∀ᶠ n : ℕ in atTop,
      normedCubeMean m n (critMidCenter n) (starW n) ≤
        (1 + starW n / (2 * starR n)) ^ 2 * (1 + starH m n / starW n) ^ 3 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn1 => ?_⟩
    let h := starH m n; let R := starR n; let W := starW n
    have hh : 0 < h := starH_pos hm n
    have hR : 0 < R := starR_pos n
    have hW : 0 < W := starW_pos n
    let S : Finset (Fin 3 → ℤ) :=
      (shellIdx m n).filter fun k => ∀ i : Fin 3, |(k i : ℝ) * h - critMidCenter n i| ≤ W / 2
    have hcard_eq : (cubeStars m n (critMidCenter n) W).card = S.card := by
      have himg : cubeStars m n (critMidCenter n) W = S.image (latPt h) := by
        ext p
        simp only [cubeStars, S, shellStars, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hc⟩; exact ⟨k, ⟨hk, hc⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hc⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hc⟩
      rw [himg, Finset.card_image_of_injective _ (latPt_injective hh)]
    have hc := card_cube_int_le (S := S) (x := critMidCenter n) (h := h) (D := W / 2) hh
      (by linarith) (fun k hk i => (Finset.mem_filter.mp hk).2 i)
    have h2D : 2 * (W / 2) / h + 1 = W / h + 1 := by ring
    rw [h2D] at hc
    have hcube3 := starH_cube hm n
    have hrew : m * (W / h + 1) ^ 3 / W ^ 3 = (1 + h / W) ^ 3 / R ^ 2 := by
      have : h ^ 3 = m * R ^ 2 := hcube3
      have hf : 1 + h / W = h * (W / h + 1) / W := by field_simp [hW.ne', hh.ne']
      rw [hf, div_pow, mul_pow, this]
      field_simp [hW.ne', hR.ne']
    have hnorm_eq : norm3 (critMidCenter n) ^ 2 / R ^ 2 = (1 + W / (2 * R)) ^ 2 := by
      rw [critMidCenter_norm]
      field_simp [hR.ne']; ring
    unfold normedCubeMean cubeMean
    rw [hcard_eq]
    have hm1 : m * (S.card : ℝ) / W ^ 3 ≤ (1 + h / W) ^ 3 / R ^ 2 := by
      rw [← hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc hm.le) (by positivity)
    calc norm3 (critMidCenter n) ^ 2 * (m * (S.card : ℝ) / W ^ 3)
        ≤ norm3 (critMidCenter n) ^ 2 * ((1 + h / W) ^ 3 / R ^ 2) :=
          mul_le_mul_of_nonneg_left hm1 (sq_nonneg _)
      _ = (norm3 (critMidCenter n) ^ 2 / R ^ 2) * (1 + h / W) ^ 3 := by ring
      _ = (1 + W / (2 * R)) ^ 2 * (1 + h / W) ^ 3 := by rw [hnorm_eq]
  have ht_lo : Tendsto (fun n => (1 - starW n / starR n - starH m n / starW n) * (1 - starH m n / starW n) ^ 2)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 1 - starW n / starR n - starH m n / starW n) atTop (𝓝 (1 - 0 - 0)) :=
      (tendsto_const_nhds.sub tendsto_starW_div_starR).sub (tendsto_starH_div_starW hm)
    have h2 : Tendsto (fun n => (1 - starH m n / starW n) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
      (tendsto_const_nhds.sub (tendsto_starH_div_starW hm)).pow 2
    simpa using h1.mul h2
  have ht_hi : Tendsto (fun n => (1 + starW n / (2 * starR n)) ^ 2 * (1 + starH m n / starW n) ^ 3)
      atTop (𝓝 1) := by
    have hwr2 : Tendsto (fun n => starW n / (2 * starR n)) atTop (𝓝 0) := by
      have : (fun n => starW n / (2 * starR n)) = fun n => (1 / 2 : ℝ) * (starW n / starR n) := by
        funext n; ring
      rw [this]
      simpa using tendsto_starW_div_starR.const_mul (1 / 2 : ℝ)
    have h1 : Tendsto (fun n => (1 + starW n / (2 * starR n)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add hwr2).pow 2
    have h2 : Tendsto (fun n => (1 + starH m n / starW n) ^ 3) atTop (𝓝 ((1 + 0) ^ 3)) :=
      (tendsto_const_nhds.add (tendsto_starH_div_starW hm)).pow 3
    simpa using h1.mul h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi hlo hhi

private lemma tendsto_critOuterCenter {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n => normedCubeMean m n (critOuterCenter n) (starScale ((4 : ℝ) / 5) n)) atTop (𝓝 (3 / 4 : ℝ)) := by
  have heq : (fun n => normedCubeMean m n (critOuterCenter n) (starScale ((4 : ℝ) / 5) n)) =
      fun n => normedCubeMean m n (critOuterCenter n) (starW n) := by
    funext n; rw [starScale_four_fifths]
  rw [heq]
  have hlo : ∀ᶠ n : ℕ in atTop,
      (3 / 4 - starW n / starR n - starH m n / starW n) * (1 - starH m n / starW n) ^ 2 ≤
        normedCubeMean m n (critOuterCenter n) (starW n) := by
    rcases Filter.eventually_atTop.mp ((tendsto_starH_div_starW hm).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))) with ⟨N₁, hN₁⟩
    refine Filter.eventually_atTop.mpr ⟨max N₁ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hhW : starH m n / starW n < 1 / 4 := hN₁ n (le_trans (le_max_left _ _) hn)
    let h := starH m n; let R := starR n; let W := starW n
    have hh : 0 < h := starH_pos hm n
    have hR : 0 < R := starR_pos n
    have hW : 0 < W := starW_pos n
    have hWR : W / R ≤ 1 / 8 := by
      rw [starW_div_starR n]
      calc ((1 : ℝ) / 8) ^ n ≤ ((1 : ℝ) / 8) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn1
        _ = 1 / 8 := pow_one _
    have hW2 : W ^ 2 / R ≤ W / 8 := by
      have := mul_le_mul_of_nonneg_right hWR hW.le
      calc W ^ 2 / R = (W / R) * W := by ring
        _ ≤ (1 / 8) * W := this
        _ = W / 8 := by ring
    let lo := R + W / 4
    let hi := R + W - W ^ 2 / R
    have hle_lohi : lo ≤ hi := by dsimp only [lo, hi]; linarith
    let I₀ : Finset ℤ := Finset.Icc ⌈lo / h⌉ ⌊hi / h⌋
    let I₁ : Finset ℤ := Finset.Icc ⌈-(W / 2) / h⌉ ⌊(W / 2) / h⌋
    let L : Finset (Fin 3 → ℤ) := Fintype.piFinset ![I₀, I₁, I₁]
    have hmap : L.image (latPt h) ⊆ cubeStars m n (critOuterCenter n) W := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      rw [Fintype.mem_piFinset] at hk
      have hk0 : k 0 ∈ I₀ := hk 0
      have hk1 : k 1 ∈ I₁ := hk 1
      have hk2 : k 2 ∈ I₁ := hk 2
      rw [Finset.mem_Icc] at hk0 hk1 hk2
      have hp0_lo : lo ≤ latPt h k 0 := (div_le_iff₀ hh).mp (le_trans (Int.le_ceil _) (by exact_mod_cast hk0.1))
      have hp0_hi : latPt h k 0 ≤ hi := (le_div_iff₀ hh).mp (le_trans (by exact_mod_cast hk0.2) (Int.floor_le _))
      have hp1 : |latPt h k 1| ≤ W / 2 := by
        rw [abs_le]
        exact ⟨(div_le_iff₀ hh).mp (le_trans (Int.le_ceil _) (by exact_mod_cast hk1.1)),
               (le_div_iff₀ hh).mp (le_trans (by exact_mod_cast hk1.2) (Int.floor_le _))⟩
      have hp2 : |latPt h k 2| ≤ W / 2 := by
        rw [abs_le]
        exact ⟨(div_le_iff₀ hh).mp (le_trans (Int.le_ceil _) (by exact_mod_cast hk2.1)),
               (le_div_iff₀ hh).mp (le_trans (by exact_mod_cast hk2.2) (Int.floor_le _))⟩
      have hshell := box_in_shellStars hm hn1 (by dsimp only [lo]; linarith : R ≤ lo)
        (le_rfl : hi ≤ R + W - W ^ 2 / R) ⟨hp0_lo, hp0_hi⟩ hp1 hp2 ⟨k, rfl⟩
      have hcube : latPt h k ∈ cube3 (critOuterCenter n) W := by
        intro i; fin_cases i
        · change |latPt h k 0 - critOuterCenter n 0| ≤ W / 2
          have hc0 : critOuterCenter n 0 = R + 3 * W / 4 := rfl
          rw [hc0, abs_le]
          have hhi_le : hi ≤ R + W := by
            have : 0 ≤ W ^ 2 / R := by positivity
            dsimp only [hi]; linarith
          dsimp only [lo] at hp0_lo
          constructor <;> linarith
        · change |latPt h k 1 - critOuterCenter n 1| ≤ W / 2
          have hc1 : critOuterCenter n 1 = 0 := rfl
          rw [hc1, sub_zero]; exact hp1
        · change |latPt h k 2 - critOuterCenter n 2| ≤ W / 2
          have hc2 : critOuterCenter n 2 = 0 := rfl
          rw [hc2, sub_zero]; exact hp2
      exact Finset.mem_filter.mpr ⟨hshell, hcube⟩
    have hcard_ge : (L.card : ℝ) ≤ ((cubeStars m n (critOuterCenter n) W).card : ℝ) := by
      have h1 := Finset.card_le_card hmap
      rw [Finset.card_image_of_injective _ (latPt_injective hh)] at h1
      exact_mod_cast h1
    have hI0 : (hi - lo) / h - 1 ≤ (I₀.card : ℝ) := by
      have := card_Icc_int_ge (div_le_div_of_nonneg_right hle_lohi hh.le)
      have hlen : hi / h - lo / h = (hi - lo) / h := by ring
      linarith
    have hI1 : W / h - 1 ≤ (I₁.card : ℝ) := by
      have := card_Icc_int_ge (div_le_div_of_nonneg_right (by linarith : -(W / 2) ≤ W / 2) hh.le)
      have hlen : (W / 2) / h - (-(W / 2)) / h = W / h := by ring
      linarith
    have hp0 : 0 ≤ (hi - lo) / h - 1 := by
      have h58 : (5 / 8 : ℝ) * W ≤ hi - lo := by dsimp only [lo, hi]; linarith
      have : h < W / 4 := (div_lt_iff₀ hW).mp hhW |>.trans_eq (by ring)
      have : 1 ≤ (hi - lo) / h := (one_le_div hh).mpr (by linarith)
      linarith
    have hL : ((hi - lo) / h - 1) * (W / h - 1) ^ 2 ≤ (L.card : ℝ) := by
      have hL_eq : (L.card : ℝ) = (I₀.card : ℝ) * (I₁.card : ℝ) * (I₁.card : ℝ) := by
        dsimp only [L]
        rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_three]
        rfl
      rw [hL_eq]
      have hp1 : 0 ≤ W / h - 1 := by
        have : h / W < 1 := by linarith
        exact sub_nonneg.mpr ((one_le_div hh).mpr ((div_lt_one hW).mp this).le)
      have hsq : (W / h - 1) ^ 2 ≤ (I₁.card : ℝ) * (I₁.card : ℝ) := by
        nlinarith [mul_le_mul hI1 hI1 hp1 (le_trans hp1 hI1)]
      calc ((hi - lo) / h - 1) * (W / h - 1) ^ 2
          ≤ (I₀.card : ℝ) * ((I₁.card : ℝ) * (I₁.card : ℝ)) :=
            mul_le_mul hI0 hsq (sq_nonneg _) (Nat.cast_nonneg _)
        _ = (I₀.card : ℝ) * (I₁.card : ℝ) * (I₁.card : ℝ) := by ring
    have hbox_le := le_trans hL hcard_ge
    have hcube3 := starH_cube hm n
    have hnorm : R ≤ norm3 (critOuterCenter n) := by rw [critOuterCenter_norm]; linarith
    have hxsq : R ^ 2 ≤ norm3 (critOuterCenter n) ^ 2 := by nlinarith [hR, norm3_nonneg (critOuterCenter n)]
    have hrew : (3 / 4 - W / R - h / W) * (1 - h / W) ^ 2 =
        R ^ 2 * (m * (((hi - lo) / h - 1) * (W / h - 1) ^ 2) / W ^ 3) := by
      have : h ^ 3 = m * R ^ 2 := hcube3
      have hdif : hi - lo = 3 * W / 4 - W ^ 2 / R := by dsimp only [lo, hi]; ring
      rw [hdif]
      have hf1 : 3 / 4 - W / R - h / W = h * ((3 * W / 4 - W ^ 2 / R) / h - 1) / W := by
        field_simp [hR.ne', hW.ne', hh.ne']
      have hf2 : 1 - h / W = h * (W / h - 1) / W := by field_simp [hW.ne', hh.ne']
      rw [hf1, hf2, div_pow, mul_pow]
      field_simp [hW.ne', hm.ne', hR.ne']
      rw [this]
      ring
    unfold normedCubeMean cubeMean
    have hpos_m : 0 ≤ m * (((hi - lo) / h - 1) * (W / h - 1) ^ 2) / W ^ 3 :=
      div_nonneg (mul_nonneg hm.le (mul_nonneg hp0 (sq_nonneg _))) (by positivity)
    calc (3 / 4 - W / R - h / W) * (1 - h / W) ^ 2
        = R ^ 2 * (m * (((hi - lo) / h - 1) * (W / h - 1) ^ 2) / W ^ 3) := hrew
      _ ≤ norm3 (critOuterCenter n) ^ 2 * (m * ((cubeStars m n (critOuterCenter n) W).card : ℝ) / W ^ 3) := by
          apply mul_le_mul hxsq _ hpos_m (sq_nonneg _)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbox_le hm.le) (by positivity)
  have hhi : ∀ᶠ n : ℕ in atTop,
      normedCubeMean m n (critOuterCenter n) (starW n) ≤
        (1 + 3 * starW n / (4 * starR n)) ^ 2 * ((3 / 4 : ℝ) + starH m n / starW n) *
          (1 + starH m n / starW n) ^ 2 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn1 => ?_⟩
    let h := starH m n; let R := starR n; let W := starW n
    have hh : 0 < h := starH_pos hm n
    have hR : 0 < R := starR_pos n
    have hW : 0 < W := starW_pos n
    let S : Finset (Fin 3 → ℤ) :=
      (shellIdx m n).filter fun k => ∀ i : Fin 3, |(k i : ℝ) * h - critOuterCenter n i| ≤ W / 2
    have hcard_eq : (cubeStars m n (critOuterCenter n) W).card = S.card := by
      have himg : cubeStars m n (critOuterCenter n) W = S.image (latPt h) := by
        ext p
        simp only [cubeStars, S, shellStars, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hc⟩; exact ⟨k, ⟨hk, hc⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hc⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hc⟩
      rw [himg, Finset.card_image_of_injective _ (latPt_injective hh)]
    let I₀ : Finset ℤ := Finset.Icc ⌈(R + W / 4) / h⌉ ⌊(R + W) / h⌋
    let I₁ : Finset ℤ := Finset.Icc ⌈-(W / 2) / h⌉ ⌊(W / 2) / h⌋
    have hsub : S ⊆ Fintype.piFinset ![I₀, I₁, I₁] := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hk_idx, hk_box⟩
      have hshell := (mem_shellIdx_iff hm hn1 k).mp hk_idx
      rw [Fintype.mem_piFinset]
      intro i; fin_cases i
      · change k 0 ∈ I₀
        rw [Finset.mem_Icc]
        have hb0 := abs_le.mp (hk_box 0)
        have hc0 : critOuterCenter n 0 = R + 3 * W / 4 := rfl
        rw [hc0] at hb0
        have h0_hi : (k 0 : ℝ) * h ≤ R + W :=
          le_trans (le_trans (le_abs_self _) (abs_le_norm3 (latPt h k) 0)) hshell.2
        exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hh).mpr (by linarith)),
               Int.le_floor.mpr ((le_div_iff₀ hh).mpr h0_hi)⟩
      · change k 1 ∈ I₁
        rw [Finset.mem_Icc]
        have hb1 := abs_le.mp (hk_box 1)
        have hc1 : critOuterCenter n 1 = 0 := rfl
        rw [hc1, sub_zero] at hb1
        exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hh).mpr hb1.1),
               Int.le_floor.mpr ((le_div_iff₀ hh).mpr hb1.2)⟩
      · change k 2 ∈ I₁
        rw [Finset.mem_Icc]
        have hb2 := abs_le.mp (hk_box 2)
        have hc2 : critOuterCenter n 2 = 0 := rfl
        rw [hc2, sub_zero] at hb2
        exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hh).mpr hb2.1),
               Int.le_floor.mpr ((le_div_iff₀ hh).mpr hb2.2)⟩
    have hS_le : (S.card : ℝ) ≤ (3 * W / (4 * h) + 1) * (W / h + 1) ^ 2 := by
      have h1 : (S.card : ℝ) ≤ (I₀.card : ℝ) * (I₁.card : ℝ) * (I₁.card : ℝ) := by
        have h1' : (S.card : ℝ) ≤ ((Fintype.piFinset ![I₀, I₁, I₁]).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_three] at h1'
        exact h1'
      have hI0 : (I₀.card : ℝ) ≤ 3 * W / (4 * h) + 1 := by
        refine card_int_le_of_diam (by positivity) fun a ha b hb => ?_
        rw [Finset.mem_Icc] at ha hb
        have ha_hi : (a : ℝ) ≤ (R + W) / h := le_trans (by exact_mod_cast ha.2) (Int.floor_le _)
        have hb_lo : (R + W / 4) / h ≤ (b : ℝ) := le_trans (Int.le_ceil _) (by exact_mod_cast hb.1)
        have hdif : ((a - b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) := by push_cast; ring
        have hspan : (R + W) / h - (R + W / 4) / h = 3 * W / (4 * h) := by ring
        linarith
      have hI1 : (I₁.card : ℝ) ≤ W / h + 1 := by
        refine card_int_le_of_diam (by positivity) fun a ha b hb => ?_
        rw [Finset.mem_Icc] at ha hb
        have ha_hi : (a : ℝ) ≤ (W / 2) / h := le_trans (by exact_mod_cast ha.2) (Int.floor_le _)
        have hb_lo : -(W / 2) / h ≤ (b : ℝ) := le_trans (Int.le_ceil _) (by exact_mod_cast hb.1)
        have hdif : ((a - b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) := by push_cast; ring
        have hspan : (W / 2) / h - (-(W / 2)) / h = W / h := by ring
        linarith
      have h12 : (I₁.card : ℝ) * (I₁.card : ℝ) ≤ (W / h + 1) ^ 2 := by
        have hp : 0 ≤ W / h + 1 := by positivity
        nlinarith [mul_le_mul hI1 hI1 (Nat.cast_nonneg _) hp]
      calc (S.card : ℝ) ≤ (I₀.card : ℝ) * ((I₁.card : ℝ) * (I₁.card : ℝ)) := by linarith
        _ ≤ (3 * W / (4 * h) + 1) * (W / h + 1) ^ 2 :=
            mul_le_mul hI0 h12 (by positivity) (by positivity)
    have hcube3 := starH_cube hm n
    have hrew : m * ((3 * W / (4 * h) + 1) * (W / h + 1) ^ 2) / W ^ 3 =
        ((3 / 4 : ℝ) + h / W) * (1 + h / W) ^ 2 / R ^ 2 := by
      have : h ^ 3 = m * R ^ 2 := hcube3
      have hf1 : (3 / 4 : ℝ) + h / W = h * (3 * W / (4 * h) + 1) / W := by
        field_simp [hW.ne', hh.ne']
      have hf2 : 1 + h / W = h * (W / h + 1) / W := by field_simp [hW.ne', hh.ne']
      rw [hf1, hf2, div_pow, mul_pow]
      field_simp [hW.ne', hR.ne']
      rw [this]
    have hnorm_eq : norm3 (critOuterCenter n) ^ 2 / R ^ 2 = (1 + 3 * W / (4 * R)) ^ 2 := by
      rw [critOuterCenter_norm]; field_simp [hR.ne']; ring
    unfold normedCubeMean cubeMean
    rw [hcard_eq]
    have hm1 : m * (S.card : ℝ) / W ^ 3 ≤ ((3 / 4 : ℝ) + h / W) * (1 + h / W) ^ 2 / R ^ 2 := by
      rw [← hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le hm.le) (by positivity)
    calc norm3 (critOuterCenter n) ^ 2 * (m * (S.card : ℝ) / W ^ 3)
        ≤ norm3 (critOuterCenter n) ^ 2 * (((3 / 4 : ℝ) + h / W) * (1 + h / W) ^ 2 / R ^ 2) :=
          mul_le_mul_of_nonneg_left hm1 (sq_nonneg _)
      _ = (norm3 (critOuterCenter n) ^ 2 / R ^ 2) * ((3 / 4 : ℝ) + h / W) * (1 + h / W) ^ 2 := by ring
      _ = (1 + 3 * W / (4 * R)) ^ 2 * ((3 / 4 : ℝ) + h / W) * (1 + h / W) ^ 2 := by rw [hnorm_eq]
  have ht_lo : Tendsto (fun n => (3 / 4 - starW n / starR n - starH m n / starW n) * (1 - starH m n / starW n) ^ 2)
      atTop (𝓝 (3 / 4 : ℝ)) := by
    have h1 : Tendsto (fun n => 3 / 4 - starW n / starR n - starH m n / starW n) atTop (𝓝 ((3 / 4 : ℝ) - 0 - 0)) :=
      (tendsto_const_nhds.sub tendsto_starW_div_starR).sub (tendsto_starH_div_starW hm)
    have h2 : Tendsto (fun n => (1 - starH m n / starW n) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
      (tendsto_const_nhds.sub (tendsto_starH_div_starW hm)).pow 2
    simpa using h1.mul h2
  have ht_hi : Tendsto (fun n => (1 + 3 * starW n / (4 * starR n)) ^ 2 * ((3 / 4 : ℝ) + starH m n / starW n) *
      (1 + starH m n / starW n) ^ 2) atTop (𝓝 (3 / 4 : ℝ)) := by
    have hwr34 : Tendsto (fun n => 3 * starW n / (4 * starR n)) atTop (𝓝 0) := by
      have : (fun n => 3 * starW n / (4 * starR n)) = fun n => (3 / 4 : ℝ) * (starW n / starR n) := by
        funext n; ring
      rw [this]
      simpa using tendsto_starW_div_starR.const_mul (3 / 4 : ℝ)
    have h1 : Tendsto (fun n => (1 + 3 * starW n / (4 * starR n)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add hwr34).pow 2
    have h2 : Tendsto (fun n => (3 / 4 : ℝ) + starH m n / starW n) atTop (𝓝 ((3 / 4 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_starH_div_starW hm)
    have h3 : Tendsto (fun n => (1 + starH m n / starW n) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add (tendsto_starH_div_starW hm)).pow 2
    simpa using (h1.mul h2).mul h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi hlo hhi

/-! ## 4. Main theorem statements -/

theorem eqStarsScaleRegimes : EqStarsScaleRegimes := by
  intro m hm
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Scale admissibility across 2/3 < β < 1
    intro β hβ_lo hβ_hi
    refine ⟨tendsto_starScale_div_starH hm hβ_lo, tendsto_starScale_div_starR hβ_hi, ?_⟩
    rcases Filter.eventually_atTop.mp ((tendsto_starScale_div_starR hβ_hi).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))) with ⟨N₁, hN₁⟩
    refine ⟨max N₁ 1, fun n hn x hx k hk p hp => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have haR : starScale β n ≤ starR n / 16 := by
      have := hN₁ n (le_trans (le_max_left _ _) hn)
      exact (div_le_iff₀ (starR_pos n)).mp this |>.trans_eq (by ring)
    exact other_shell_not_mem_cube hm hn1 (starScale_pos β n).le haR hx.1 hx.2 hk hp
  · -- Part 2: Sub-thickness uniform convergence to 1 for 2/3 < β < 4/5
    intro β hβ_lo hβ_hi
    have hlt1 : β < 1 := by linarith
    have hev_bounds : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x : Pt3, inMiddleShell n x →
        (1 - starH m n / starScale β n) ^ 3 ≤ normedCubeMean m n x (starScale β n) ∧
        normedCubeMean m n x (starScale β n) ≤
          (1 + 3 * starW n / (4 * starR n)) ^ 2 * (1 + starH m n / starScale β n) ^ 3 := by
      rcases Filter.eventually_atTop.mp ((tendsto_starScale_div_starH hm hβ_lo).eventually
        (Filter.eventually_ge_atTop (1 : ℝ))) with ⟨N₁, hN₁⟩
      rcases Filter.eventually_atTop.mp ((tendsto_starScale_div_starW_zero hβ_hi).eventually
        (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))) with ⟨N₂, hN₂⟩
      refine ⟨max (max N₁ N₂) 1, fun n hn x hx => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have haH : starH m n ≤ starScale β n :=
        (one_le_div (starH_pos hm n)).mp (hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)))
      have haW : starScale β n ≤ starW n / 4 := by
        have := hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
        exact ((div_le_iff₀ (starW_pos n)).mp this).trans_eq (by ring)
      exact subthickness_bounds hm hn1 (starScale_pos β n) haH haW hx
    refine ⟨hev_bounds, ?_⟩
    intro ε hε
    rcases hev_bounds with ⟨N₀, hN₀⟩
    have hha_zero : Tendsto (fun n => starH m n / starScale β n) atTop (𝓝 0) := by
      have : (fun n => starH m n / starScale β n) = fun n => (starScale β n / starH m n)⁻¹ := by
        funext n; simp [inv_div]
      rw [this]
      exact (tendsto_starScale_div_starH hm hβ_lo).inv_tendsto_atTop
    have ht_lo : Tendsto (fun n => (1 - starH m n / starScale β n) ^ 3) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hha_zero).pow 3
    have ht_hi : Tendsto (fun n => (1 + 3 * starW n / (4 * starR n)) ^ 2 * (1 + starH m n / starScale β n) ^ 3)
        atTop (𝓝 1) := by
      have hwr34 : Tendsto (fun n => 3 * starW n / (4 * starR n)) atTop (𝓝 0) := by
        have : (fun n => 3 * starW n / (4 * starR n)) = fun n => (3 / 4 : ℝ) * (starW n / starR n) := by
          funext n; ring
        rw [this]
        simpa using tendsto_starW_div_starR.const_mul (3 / 4 : ℝ)
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hwr34).pow 2).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).add hha_zero).pow 3)
    rcases Filter.eventually_atTop.mp (ht_lo.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))) with ⟨N₁, hN₁⟩
    rcases Filter.eventually_atTop.mp (ht_hi.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))) with ⟨N₂, hN₂⟩
    refine ⟨max N₀ (max N₁ N₂), fun n hn x hx => ?_⟩
    have hbounds := hN₀ n (le_trans (le_max_left _ _) hn) x hx
    have h1 := hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    have h2 := hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · -- Part 3: Super-thickness quantitative decay to 0 for 4/5 < β < 1
    intro β hβ_lo hβ_hi
    have hev_bounds : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x : Pt3, inMiddleShell n x →
        0 ≤ normedCubeMean m n x (starScale β n) ∧
        normedCubeMean m n x (starScale β n) ≤ 112 * (starR n) ^ ((4 : ℝ) / 5 - β) := by
      rcases Filter.eventually_atTop.mp ((tendsto_starH_div_starW hm).eventually
        (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))) with ⟨N₁, hN₁⟩
      rcases Filter.eventually_atTop.mp ((tendsto_starScale_div_starW_top hβ_lo).eventually
        (Filter.eventually_ge_atTop (1 : ℝ))) with ⟨N₂, hN₂⟩
      rcases Filter.eventually_atTop.mp ((tendsto_starScale_div_starR hβ_hi).eventually
        (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))) with ⟨N₃, hN₃⟩
      refine ⟨max (max N₁ N₂) (max N₃ 1), fun n hn x hx => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have hhW : starH m n ≤ starW n := by
        have := hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
        exact (div_le_one (starW_pos n)).mp this
      have hWa : starW n ≤ starScale β n :=
        (one_le_div (starW_pos n)).mp (hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)))
      have haR : starScale β n ≤ starR n / 2 := by
        have := hN₃ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
        exact ((div_le_iff₀ (starR_pos n)).mp this).trans_eq (by ring)
      have hb := superthickness_bound hm hn1 (starScale_pos β n) hhW hWa haR hx
      rw [starW_div_starScale β n] at hb
      exact hb
    refine ⟨hev_bounds, ?_⟩
    intro ε hε
    rcases hev_bounds with ⟨N₀, hN₀⟩
    have ht_zero : Tendsto (fun n => 112 * (starR n) ^ ((4 : ℝ) / 5 - β)) atTop (𝓝 0) := by
      have heq : (fun n => 112 * (starR n) ^ ((4 : ℝ) / 5 - β)) =
          fun n => 112 * (starW n / starScale β n) := by
        funext n; rw [starW_div_starScale β n]
      rw [heq]
      have hinv : Tendsto (fun n => starW n / starScale β n) atTop (𝓝 0) := by
        have : (fun n => starW n / starScale β n) = fun n => (starScale β n / starW n)⁻¹ := by
          funext n; simp [inv_div]
        rw [this]
        exact (tendsto_starScale_div_starW_top hβ_lo).inv_tendsto_atTop
      simpa using hinv.const_mul (112 : ℝ)
    rcases Filter.eventually_atTop.mp (ht_zero.eventually (gt_mem_nhds hε)) with ⟨N₁, hN₁⟩
    refine ⟨max N₀ N₁, fun n hn x hx => ?_⟩
    have hb := hN₀ n (le_trans (le_max_left _ _) hn) x hx
    have hu := hN₁ n (le_trans (le_max_right _ _) hn)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem eqStarsCriticalScaleBoundary : EqStarsCriticalScaleBoundary := by
  intro m hm
  refine ⟨?_, tendsto_critMidCenter hm, tendsto_critOuterCenter hm⟩
  intro n
  have hW := starW_pos n
  refine ⟨starScale_four_fifths n, ?_, ?_⟩
  · unfold inMiddleShell; rw [critMidCenter_norm]; constructor <;> linarith
  · unfold inMiddleShell; rw [critOuterCenter_norm]; constructor <;> linarith

end Einstein1917.Kosmologie
