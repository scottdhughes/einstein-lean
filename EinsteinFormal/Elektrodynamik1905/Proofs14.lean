import EinsteinFormal.Elektrodynamik1905.Statements14
import EinsteinFormal.Elektrodynamik1905.Proofs12

/-!
# Proofs of the statements for §§ 1–2 of *Zur Elektrodynamik bewegter Körper* (1905)

Proves `EinsteinFormal.Elektrodynamik1905.Statements14`:
* p. 894: the ray `rayX 0 s V` is at d exactly at s + d/V and the reflected ray is back at 0 exactly at s + 2d/V
  (linear equations in t, cleared with V ≠ 0); the readings of the two clocks make the printed condition
  (d/V + b − a) = (d/V + a − b), that is a = b; the round trip on one clock is 2d/V, so 2d/(2d/V) = V; the assumed
  relations 1. and 2. follow from `synchronous_iff`, `Synchronous V d a b ↔ a = b` (specialize the definition at
  s = 0 for the forward direction);
* p. 895: the "Lichtweg" |x(t₁) − x(t₀)| of either ray is V(t₁ − t₀) (`abs_of_pos`, `abs_neg`), and the "Zeitdauer"
  on two synchronous clocks is t₁ − t₀;
* pp. 896–897: the meeting of the ray from A with B, x_A + vt_A + V(t_B − t_A) = x_A + r + vt_B, is
  (V − v)(t_B − t_A) = r, and the return x_A + r + vt_B − V(t′_A − t_B) = x_A + vt′_A is (V + v)(t′_A − t_B) = r;
  the asymmetry r/(V − v) − r/(V + v) = 2rv/(V² − v²) vanishes exactly at v = 0 for r ≠ 0.

Unprinted remarks: `sync_iff_midpoint` (the p. 894 condition is the p. 898 form of leg 12), and the two claims § 2
promises for later, proved with `lorentz` of leg 12: `rod_length_in_K` (p. 896, "von l verschieden": the rod of rest
length l has the length l√(1 − (v/V)²) in K) and `simultaneity_relative` (p. 897, two events simultaneous in K are not
simultaneous in k when v ≠ 0); `sync_reverse_ray` (relation 1. of p. 894 with the reverse ray computed, which
`Eq894Relations` (ii) states by exchanging the constants).
-/


namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-! ## pp. 894–895: the definition of synchronism, the universal constant, the assumed relations, the text line -/

/-! ### p. 894: the definition of synchronism, the universal constant, the assumed relations -/

theorem eq894Sync : Eq894Sync := by
  intro V d a b s hV _hd
  have hV0 : V ≠ 0 := hV.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro t
    simp only [rayX, zero_add]
    constructor
    · intro h
      have h1 : t - s = d / V := by
        rw [eq_div_iff hV0]
        linarith
      linarith
    · intro h
      rw [h, add_sub_cancel_left]
      field_simp
  · intro t
    simp only [rayX]
    constructor
    · intro h
      have h1 : t - (s + d / V) = d / V := by
        rw [eq_div_iff hV0]
        linarith
      have h2 : 2 * d / V = 2 * (d / V) := by ring
      linarith
    · intro h
      rw [h, show s + 2 * d / V - (s + d / V) = d / V by ring]
      have hVd : V * (d / V) = d := by field_simp
      linarith
  · simp only [clock]
    have h2 : 2 * d / V = 2 * (d / V) := by ring
    constructor <;> intro h <;> linarith

theorem eq894Const : Eq894Const := by
  intro V d a s hV hd
  have hV0 : V ≠ 0 := hV.ne'
  have hd0 : d ≠ 0 := hd.ne'
  have h1 : clock a (s + 2 * d / V) - clock a s = 2 * d / V := by
    simp only [clock]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  field_simp

/-- In the model `Synchronous V d a b` is a = b, for every V and d (no hypothesis needed). -/
theorem synchronous_iff (V d a b : ℝ) : Synchronous V d a b ↔ a = b := by
  constructor
  · intro h
    have h0 := h 0
    simp only [clock] at h0
    have h2 : 2 * d / V = 2 * (d / V) := by ring
    linarith
  · intro h s
    simp only [clock]
    rw [h]
    ring

theorem eq894Relations : Eq894Relations := by
  intro V _hV
  refine ⟨fun d a b _ => synchronous_iff V d a b, ?_, ?_, ?_⟩
  · intro d a b _ h
    exact (synchronous_iff V d b a).2 ((synchronous_iff V d a b).1 h).symm
  · intro dAB dAC dBC a b c _ _ _ hab hac
    have h1 := (synchronous_iff V dAB a b).1 hab
    have h2 := (synchronous_iff V dAC a c).1 hac
    exact (synchronous_iff V dBC b c).2 (h1.symm.trans h2)
  · intro d a b _ h t
    have h1 := (synchronous_iff V d a b).1 h
    simp only [clock, h1]

/-! ### p. 895: "Geschwindigkeit = Lichtweg/Zeitdauer" -/

theorem eq895Speed : Eq895Speed := by
  intro V x₀ t₀ t₁ hV h01
  have ht : 0 < t₁ - t₀ := sub_pos.mpr h01
  have hVt : 0 < V * (t₁ - t₀) := mul_pos hV ht
  have hA : |rayX x₀ t₀ V t₁ - rayX x₀ t₀ V t₀| = V * (t₁ - t₀) := by
    rw [show rayX x₀ t₀ V t₁ - rayX x₀ t₀ V t₀ = V * (t₁ - t₀) by simp only [rayX]; ring]
    exact abs_of_pos hVt
  have hB : |rayX x₀ t₀ (-V) t₁ - rayX x₀ t₀ (-V) t₀| = V * (t₁ - t₀) := by
    rw [show rayX x₀ t₀ (-V) t₁ - rayX x₀ t₀ (-V) t₀ = -(V * (t₁ - t₀)) by simp only [rayX]; ring, abs_neg]
    exact abs_of_pos hVt
  have hA' : |rayX x₀ t₀ V t₁ - x₀| = V * (t₁ - t₀) := by
    rw [show rayX x₀ t₀ V t₁ - x₀ = V * (t₁ - t₀) by simp only [rayX]; ring]
    exact abs_of_pos hVt
  have hB' : |rayX x₀ t₀ (-V) t₁ - x₀| = V * (t₁ - t₀) := by
    rw [show rayX x₀ t₀ (-V) t₁ - x₀ = -(V * (t₁ - t₀)) by simp only [rayX]; ring, abs_neg]
    exact abs_of_pos hVt
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]
    exact mul_div_cancel_right₀ V ht.ne'
  · rw [hB]
    exact mul_div_cancel_right₀ V ht.ne'
  · intro a b hab
    have hc : clock b t₁ - clock a t₀ = t₁ - t₀ := by
      simp only [clock, hab]
      ring
    rw [hc, hA', hB']
    exact ⟨mul_div_cancel_right₀ V ht.ne', mul_div_cancel_right₀ V ht.ne'⟩

/-! ### Unprinted remark: the p. 894 form of the condition is the p. 898 form -/

/-- The condition of p. 894, t_B − t_A = t′_A − t_B, is the form ½(τ₀ + τ₂) = τ₁ in which p. 898 (leg 12, `Eq898`)
applies it to the clocks of k. -/
theorem sync_iff_midpoint (tA tB tA' : ℝ) : tB - tA = tA' - tB ↔ 1 / 2 * (tA + tA') = tB := by
  constructor <;> intro h <;> linarith

/-! ## pp. 896–897: the light times along the moving rod; what § 2 promises for later (unprinted here) -/

theorem eq896Rod : Eq896Rod := by
  intro V v xA r tA hv
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hv
  have hVm : V - v ≠ 0 := by linarith
  have hVp : V + v ≠ 0 := by linarith
  constructor
  · intro tB
    rw [eq_div_iff hVm]
    simp only [rayX]
    constructor <;> intro h <;> nlinarith [h]
  · intro tB tA'
    rw [eq_div_iff hVp]
    simp only [rayX]
    constructor <;> intro h <;> nlinarith [h]

theorem eq897Async : Eq897Async := by
  intro V v r hv hr
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hv
  have hVm : V - v ≠ 0 := by linarith
  have hVp : V + v ≠ 0 := by linarith
  have hsq : V ^ 2 - v ^ 2 ≠ 0 := ne_of_gt (sq_sub_sq_pos hv)
  constructor
  · field_simp [hVm, hVp, hsq]
    ring
  · constructor
    · intro heq
      have heq' : r * (V + v) = r * (V - v) :=
        (div_eq_div_iff hVm hVp).mp heq
      have hrv : r * v = 0 := by nlinarith [heq']
      exact (mul_eq_zero.mp hrv).resolve_left (ne_of_gt hr)
    · intro hv0
      subst v
      simp

/-- p. 896, "finden, daß sie [die Länge des bewegten Stabes im ruhenden System] von l verschieden ist" (proved with §
3's transformation, which § 2 does not have yet): the rod at rest in k from ξ = 0 to ξ = l on the Ξ axis has, at the
time t of K, its ends at x = vt and x = vt + l√(1 − (v/V)²): the point (x, 0, 0, t) has ξ = 0 exactly when x = vt, and ξ
= l exactly when x = vt + l√(1 − (v/V)²); so r_AB = l√(1 − (v/V)²), and r_AB ≠ l when v ≠ 0 and l ≠ 0. -/
theorem rod_length_in_K {V v : ℝ} (hv : |v| < V) (l t x : ℝ) :
    (lorentz V v (ev x 0 0 t) 0 = 0 ↔ x = v * t)
    ∧ (lorentz V v (ev x 0 0 t) 0 = l ↔ x = v * t + l * Real.sqrt (1 - (v / V) ^ 2))
    ∧ (v ≠ 0 → l ≠ 0 → l * Real.sqrt (1 - (v / V) ^ 2) ≠ l) := by
  let s : ℝ := Real.sqrt (1 - (v / V) ^ 2)
  have hspos : 0 < s := Real.sqrt_pos.mpr (one_sub_sq_pos hv)
  have hsne : s ≠ 0 := ne_of_gt hspos
  have hbs : beta V v * s = 1 := by
    change (1 / s) * s = 1
    field_simp [hsne]
  have hbne : beta V v ≠ 0 := ne_of_gt (beta_pos hv)
  simp only [lorentz, lorPhi, ev, one_mul]
  change (beta V v * (x - v * t) = 0 ↔ x = v * t)
    ∧ (beta V v * (x - v * t) = l ↔ x = v * t + l * s)
    ∧ (v ≠ 0 → l ≠ 0 → l * s ≠ l)
  constructor
  · constructor
    · intro h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hbne)
    · intro h
      rw [h]
      ring
  constructor
  · constructor
    · intro h
      have h' : x - v * t = l * s := by
        calc
          x - v * t = (beta V v * s) * (x - v * t) := by rw [hbs]; ring
          _ = (beta V v * (x - v * t)) * s := by ring
          _ = l * s := by rw [h]
      linarith
    · intro h
      have h' : x - v * t = l * s := by linarith
      calc
        beta V v * (x - v * t) = beta V v * (l * s) := by rw [h']
        _ = l * (beta V v * s) := by ring
        _ = l := by rw [hbs]; ring
  · intro hv0 hl0 heq
    have hsone : s = 1 := by
      have hmul : l * (s - 1) = 0 := by nlinarith [heq]
      have := (mul_eq_zero.mp hmul).resolve_left hl0
      linarith
    have hroot : s ^ 2 = 1 - (v / V) ^ 2 :=
      Real.sq_sqrt (le_of_lt (one_sub_sq_pos hv))
    have hvdivsq : (v / V) ^ 2 = 0 := by nlinarith [hroot, hsone]
    exact (pow_ne_zero 2 (div_ne_zero hv0 (ne_of_gt (V_pos_of_abs_lt hv)))) hvdivsq

/-- p. 897, "zwei Ereignisse, welche, von einem Koordinatensystem aus betrachtet, gleichzeitig sind, [sind] von einem
relativ zu diesem System bewegten System aus betrachtet, nicht mehr als gleichzeitige Ereignisse aufzufassen" (proved
with § 3's transformation): two events at the same time t of K at x₁ and x₂ have, in k, τ₁ − τ₂ = −βv(x₁ − x₂)/V², which
is not 0 when v ≠ 0 and x₁ ≠ x₂. -/
theorem simultaneity_relative {V v : ℝ} (hv : |v| < V) (x₁ y₁ z₁ x₂ y₂ z₂ t : ℝ) :
    lorentz V v (ev x₁ y₁ z₁ t) 3 - lorentz V v (ev x₂ y₂ z₂ t) 3 = -(beta V v * v * (x₁ - x₂) / V ^ 2)
    ∧ (v ≠ 0 → x₁ ≠ x₂ → lorentz V v (ev x₁ y₁ z₁ t) 3 ≠ lorentz V v (ev x₂ y₂ z₂ t) 3) := by
  have hVne : V ≠ 0 := ne_of_gt (V_pos_of_abs_lt hv)
  have hbne : beta V v ≠ 0 := ne_of_gt (beta_pos hv)
  simp only [lorentz, lorPhi, ev, one_mul]
  change beta V v * (t - v / V ^ 2 * x₁) - beta V v * (t - v / V ^ 2 * x₂) =
      -(beta V v * v * (x₁ - x₂) / V ^ 2)
    ∧ (v ≠ 0 → x₁ ≠ x₂ →
      beta V v * (t - v / V ^ 2 * x₁) ≠ beta V v * (t - v / V ^ 2 * x₂))
  constructor
  · ring
  · intro hv0 hx heq
    have hnum : beta V v * v * (x₁ - x₂) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hbne hv0) (sub_ne_zero.mpr hx)
    have hdiv : beta V v * v * (x₁ - x₂) / V ^ 2 ≠ 0 :=
      div_ne_zero hnum (pow_ne_zero 2 hVne)
    have hzero : -(beta V v * v * (x₁ - x₂) / V ^ 2) = 0 := by
      calc
        -(beta V v * v * (x₁ - x₂) / V ^ 2) =
            beta V v * (t - v / V ^ 2 * x₁) - beta V v * (t - v / V ^ 2 * x₂) := by ring
        _ = 0 := sub_eq_zero.mpr heq
    exact hdiv (neg_eq_zero.mp hzero)

/-! ## Unprinted -/

/-- Relation 1. of p. 894 with the reverse ray computed (`Eq894Relations` (ii) exchanges the constants without showing
that computation): a ray leaves B (at d) at the time s toward −x, is at A (at 0) exactly at s + d/V, and the reflected
ray `rayX 0 (s + d/V) V` is back at B exactly at s + 2d/V; with t_B = `clock b s`, t_A = `clock a (s + d/V)`, t′_B =
`clock b (s + 2d/V)`, the printed condition with the roles of A and B exchanged, t_A − t_B = t′_B − t_A, holds exactly
when `Synchronous V d a b` (that is, a = b). -/
theorem sync_reverse_ray (V d a b s : ℝ) (hV : 0 < V) :
    (∀ t : ℝ, rayX d s (-V) t = 0 ↔ t = s + d / V)
    ∧ (∀ t : ℝ, rayX 0 (s + d / V) V t = d ↔ t = s + 2 * d / V)
    ∧ (clock a (s + d / V) - clock b s = clock b (s + 2 * d / V) - clock a (s + d / V)
        ↔ Synchronous V d a b) := by
  have hV0 : V ≠ 0 := hV.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro t
    simp only [rayX]
    constructor
    · intro h
      have h1 : t - s = d / V := by
        rw [eq_div_iff hV0]
        linarith
      linarith
    · intro h
      rw [h, add_sub_cancel_left]
      have hVd : V * (d / V) = d := by field_simp
      linarith
  · intro t
    simp only [rayX, zero_add]
    constructor
    · intro h
      have h1 : t - (s + d / V) = d / V := by
        rw [eq_div_iff hV0]
        linarith
      have h2 : 2 * d / V = 2 * (d / V) := by ring
      linarith
    · intro h
      rw [h, show s + 2 * d / V - (s + d / V) = d / V by ring]
      field_simp
  · rw [synchronous_iff]
    simp only [clock]
    have h2 : 2 * d / V = 2 * (d / V) := by ring
    constructor <;> intro h <;> linarith

end Einstein1905.Elektrodynamik
