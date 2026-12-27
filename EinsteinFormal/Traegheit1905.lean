import Mathlib

/-!
# Einstein 1905: Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?

A. Einstein, Annalen der Physik 18 (1905), 639–641. Every displayed equation of the paper, as printed, is below as a
definition, a hypothesis or a theorem. The letters are the paper's: `V` the speed of light, `v` the speed of the second
system relative to the first, `L` the energy given off as light, `E` energies in the first system, `H` in the second,
`K` kinetic energies, `C` the additive constant.

Assumed, as in the paper (physics that Einstein takes from elsewhere or states):
* the law `l*` for the energy of a light complex in the moving system (§ 8 of the electrodynamics paper);
* conservation of energy in each system (the two balance equations of p. 640);
* `H − E = K + C`, with the same `C` before and after the emission (p. 641).

Proved:
* every algebraic step of pp. 640–641;
* what "unter Vernachlässigung von Größen vierter und höherer Ordnung" drops: an explicit bound `3|L|v⁴/V⁴` for
  `|v| ≤ V/2`, hence `O(v⁴)` as `v → 0`;
* the conclusion: if the kinetic energy is `½ m v²` up to fourth order before and after, the mass drops by `L/V²`;
* that the law `l*` follows by algebra from the two § 8 formulas it rests on (electrodynamics paper, `A'²` on p. 912 and
  `S'/S` on p. 913). Those two formulas are not in this file; they are stated in legs 16 (`A'²`) and 17 (`S'/S`) of
  `EinsteinFormal.Elektrodynamik1905`.

Not stated here: that the principle of the constancy of the velocity of light is contained in Maxwell's equations (footnote, p. 639);
that `K₀ − K₁` depends on the velocity as the kinetic energy of the electron does (p. 641; that energy is in leg 19); the number
`L/9·10²⁰` for the change of mass in grams; and the physical conclusions of p. 641: that the mass of a body is a measure of its
energy content whatever form the energy takes, the test with radium salts, and that radiation carries inertia between bodies.
-/

namespace Einstein1905.Traegheit

open Real Filter Topology Asymptotics

/-- `1/√(1 − (v/V)²)`, the factor in every display of the paper. -/
noncomputable def lorentzFactor (V v : ℝ) : ℝ := 1 / Real.sqrt (1 - (v / V) ^ 2)

/-- Page 1 (p. 639), the only display: `l* = l (1 − (v/V) cos φ)/√(1 − (v/V)²)`, the energy, measured in the moving
system, of a light complex of energy `l` sent out at angle `φ` to the direction of motion. -/
noncomputable def lstar (V v l φ : ℝ) : ℝ := l * (1 - v / V * Real.cos φ) / Real.sqrt (1 - (v / V) ^ 2)

lemma radicand_pos {V v : ℝ} (hV : 0 < V) (hv : |v| < V) : 0 < 1 - (v / V) ^ 2 := by
  have h1 : v ^ 2 < V ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hV])
  rw [div_pow, sub_pos, div_lt_one (by positivity)]
  exact h1

/-- The law `l*` from § 8 of the electrodynamics paper: with `A'² = A² (1 − (v/V) cos φ)²/(1 − (v/V)²)` (p. 912) and
`S'/S = √(1 − (v/V)²)/(1 − (v/V) cos φ)` (p. 913), the energy ratio `(A'²/8π · S')/(A²/8π · S)` is
`(1 − (v/V) cos φ)/√(1 − (v/V)²)`, as p. 913 prints it. -/
theorem energy_ratio_section8 {V v φ A A' S S' : ℝ} (hV : 0 < V) (hv : |v| < V) (hA : A ≠ 0) (hS : S ≠ 0)
    (hA' : A' ^ 2 = A ^ 2 * (1 - v / V * Real.cos φ) ^ 2 / (1 - (v / V) ^ 2))
    (hS' : S' / S = Real.sqrt (1 - (v / V) ^ 2) / (1 - v / V * Real.cos φ)) :
    (A' ^ 2 / (8 * π) * S') / (A ^ 2 / (8 * π) * S) =
      (1 - v / V * Real.cos φ) / Real.sqrt (1 - (v / V) ^ 2) := by
  have hx := radicand_pos hV hv
  have hs : 0 < Real.sqrt (1 - (v / V) ^ 2) := Real.sqrt_pos.mpr hx
  have hs2 : Real.sqrt (1 - (v / V) ^ 2) ^ 2 = 1 - (v / V) ^ 2 := Real.sq_sqrt hx.le
  have hS'' : S' = S * (Real.sqrt (1 - (v / V) ^ 2) / (1 - v / V * Real.cos φ)) := by
    rw [← hS']; field_simp
  rw [hA', hS'']
  generalize Real.sqrt (1 - (v / V) ^ 2) = s at hs hs2 ⊢
  rw [← hs2]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The second light complex goes out at `φ + π`, so its factor is `1 + (v/V) cos φ`, as p. 640 prints it. -/
lemma lstar_opposite (V v l φ : ℝ) :
    lstar V v l (φ + π) = l * (1 + v / V * Real.cos φ) / Real.sqrt (1 - (v / V) ^ 2) := by
  simp only [lstar, Real.cos_add_pi]; ring

/-- p. 640, second display, the bracket: `L/2 · (1 − (v/V) cos φ)/√… + L/2 · (1 + (v/V) cos φ)/√… = L/√(1 − (v/V)²)`. -/
theorem two_complexes (V v L φ : ℝ) :
    lstar V v (L / 2) φ + lstar V v (L / 2) (φ + π) = L * lorentzFactor V v := by
  rw [lstar_opposite]; simp only [lstar, lorentzFactor]; ring

/-- p. 640, third display: subtracting the two balance equations (first and second display of p. 640) gives
`(H₀ − E₀) − (H₁ − E₁) = L {1/√(1 − (v/V)²) − 1}`. -/
theorem balance_difference {V v L φ E₀ E₁ H₀ H₁ : ℝ}
    (hE : E₀ = E₁ + (L / 2 + L / 2))
    (hH : H₀ = H₁ + (lstar V v (L / 2) φ + lstar V v (L / 2) (φ + π))) :
    (H₀ - E₀) - (H₁ - E₁) = L * (lorentzFactor V v - 1) := by
  rw [two_complexes] at hH
  rw [hE, hH]; ring

/-- p. 641, first three displays: with `H₀ − E₀ = K₀ + C` and `H₁ − E₁ = K₁ + C`,
`K₀ − K₁ = L {1/√(1 − (v/V)²) − 1}`. -/
theorem kinetic_difference {V v L φ E₀ E₁ H₀ H₁ K₀ K₁ C : ℝ}
    (hE : E₀ = E₁ + (L / 2 + L / 2))
    (hH : H₀ = H₁ + (lstar V v (L / 2) φ + lstar V v (L / 2) (φ + π)))
    (h₀ : H₀ - E₀ = K₀ + C) (h₁ : H₁ - E₁ = K₁ + C) :
    K₀ - K₁ = L * (lorentzFactor V v - 1) := by
  have := balance_difference hE hH
  linarith

/-- The algebra under the last display: for `s > 0`, `1/s − 1 − (1 − s²)/2 = (1 − s²)² (2 + s)/(2 s (1 + s)²)`.
With `s = √(1 − (v/V)²)`, so `1 − s² = (v/V)²`, the remainder is of fourth order in `v/V`. -/
lemma remainder_identity {s : ℝ} (hs : 0 < s) :
    1 / s - 1 - (1 - s ^ 2) / 2 = (1 - s ^ 2) ^ 2 * (2 + s) / (2 * s * (1 + s) ^ 2) := by
  have h1 : (1 : ℝ) + s ≠ 0 := by positivity
  field_simp
  ring

/-- p. 641, last display, `K₀ − K₁ = L/V² · v²/2`, with what it neglects made explicit: for `|v| ≤ V/2`,
`|L {1/√(1 − (v/V)²) − 1} − L/V² · v²/2| ≤ 3 |L| v⁴/V⁴`. -/
theorem second_order {V v L : ℝ} (hV : 0 < V) (hv : |v| ≤ V / 2) :
    |L * (lorentzFactor V v - 1) - L / V ^ 2 * (v ^ 2 / 2)| ≤ 3 * |L| * v ^ 4 / V ^ 4 := by
  have hvb := abs_le.mp hv
  have hx4 : (v / V) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith [hvb.1, hvb.2]
  have hx : 0 < 1 - (v / V) ^ 2 := by linarith
  have hs2 : Real.sqrt (1 - (v / V) ^ 2) ^ 2 = 1 - (v / V) ^ 2 := Real.sq_sqrt hx.le
  have hs0 : 0 ≤ Real.sqrt (1 - (v / V) ^ 2) := Real.sqrt_nonneg _
  have hxV : L / V ^ 2 * (v ^ 2 / 2) = L * ((v / V) ^ 2 / 2) := by
    rw [div_pow]; field_simp
  have hv4 : 3 * |L| * v ^ 4 / V ^ 4 = |L| * ((v / V) ^ 2) ^ 2 * 3 := by
    rw [div_pow]; field_simp
  have hx0 : 0 ≤ (v / V) ^ 2 := sq_nonneg _
  rw [hxV, hv4, lorentzFactor]
  generalize Real.sqrt (1 - (v / V) ^ 2) = s at hs2 hs0 ⊢
  generalize (v / V) ^ 2 = x at hx0 hx4 hx hs2 ⊢
  have hs : 1 / 2 ≤ s := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  have hxs : x = 1 - s ^ 2 := by linarith
  subst hxs
  have hspos : 0 < s := by linarith
  have key : L * (1 / s - 1) - L * ((1 - s ^ 2) / 2) =
      L * ((1 - s ^ 2) ^ 2 * ((2 + s) / (2 * s * (1 + s) ^ 2))) := by
    have r := remainder_identity hspos
    rw [mul_div_assoc] at r
    rw [← r]; ring
  have hq0 : 0 ≤ (2 + s) / (2 * s * (1 + s) ^ 2) := by positivity
  have hq3 : (2 + s) / (2 * s * (1 + s) ^ 2) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have e1 : |(1 - s ^ 2) ^ 2| = (1 - s ^ 2) ^ 2 := abs_of_nonneg (sq_nonneg _)
  have e2 : |(2 + s) / (2 * s * (1 + s) ^ 2)| = (2 + s) / (2 * s * (1 + s) ^ 2) := abs_of_nonneg hq0
  rw [key, abs_mul, abs_mul, e1, e2]
  have h3 : (1 - s ^ 2) ^ 2 * ((2 + s) / (2 * s * (1 + s) ^ 2)) ≤ (1 - s ^ 2) ^ 2 * 3 :=
    mul_le_mul_of_nonneg_left hq3 (sq_nonneg _)
  nlinarith [abs_nonneg L, h3]

/-- The same as `O(v⁴)` as `v → 0`. -/
theorem second_order_isBigO {V L : ℝ} (hV : 0 < V) :
    (fun v => L * (lorentzFactor V v - 1) - L / V ^ 2 * (v ^ 2 / 2)) =O[𝓝 0] (fun v => v ^ 4) := by
  refine IsBigO.of_bound (3 * |L| / V ^ 4) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < V / 2)] with v hv
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hv
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ v ^ 4)]
  calc _ ≤ 3 * |L| * v ^ 4 / V ^ 4 := second_order hV hv
    _ = 3 * |L| / V ^ 4 * v ^ 4 := by ring

/-- A coefficient of `v²` that is `O(v⁴)` as `v → 0` is zero. -/
lemma coeff_eq_zero_of_isBigO {c : ℝ} (h : (fun v : ℝ => c * v ^ 2) =O[𝓝 0] (fun v => v ^ 4)) : c = 0 := by
  obtain ⟨C, hC⟩ := h.bound
  by_contra hc
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have h1 : ∀ᶠ v in 𝓝[≠] (0 : ℝ), |c| ≤ C * v ^ 2 := by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hv0
    have hv0' : v ≠ 0 := Set.mem_compl_singleton_iff.mp hv0
    have hv2 : 0 < v ^ 2 := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg v),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ v ^ 4)] at hv
    exact le_of_mul_le_mul_right (by nlinarith) hv2
  have h2 : ∀ᶠ v in 𝓝[≠] (0 : ℝ), C * v ^ 2 < |c| := by
    have ht : Tendsto (fun v : ℝ => C * v ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun v : ℝ => C * v ^ 2) (𝓝 0) (𝓝 (C * 0 ^ 2)) :=
        tendsto_const_nhds.mul ((continuous_pow 2).tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact ht.eventually_lt_const hcpos
  obtain ⟨v, hv1, hv2⟩ := (h1.and h2).exists
  linarith

/-- p. 641, the conclusion: "Gibt ein Körper die Energie `L` in Form von Strahlung ab, so verkleinert sich seine
Masse um `L/V²`." For each speed `v` of the second system the paper's argument gives `K₀(v) − K₁(v)` as in
`kinetic_difference`; if the kinetic energy is `½ m v²` up to fourth order before (`m₀`) and after (`m₁`) the
emission, then `m₀ − m₁ = L/V²`. -/
theorem mass_decrease {V L m₀ m₁ : ℝ} {K₀ K₁ : ℝ → ℝ} (hV : 0 < V)
    (hK : ∀ v, |v| < V → K₀ v - K₁ v = L * (lorentzFactor V v - 1))
    (h₀ : (fun v => K₀ v - m₀ * v ^ 2 / 2) =O[𝓝 0] (fun v => v ^ 4))
    (h₁ : (fun v => K₁ v - m₁ * v ^ 2 / 2) =O[𝓝 0] (fun v => v ^ 4)) :
    m₀ - m₁ = L / V ^ 2 := by
  have hev : (fun v => L * (lorentzFactor V v - 1) - L / V ^ 2 * (v ^ 2 / 2)) =ᶠ[𝓝 0]
      (fun v => K₀ v - K₁ v - L / V ^ 2 * (v ^ 2 / 2)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hV] with v hv
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
    rw [hK v hv]
  have hB := (second_order_isBigO (L := L) hV).congr' hev EventuallyEq.rfl
  have hc := coeff_eq_zero_of_isBigO (c := (m₀ - m₁ - L / V ^ 2) / 2)
    ((hB.sub (h₀.sub h₁)).congr_left (fun v => by ring))
  linarith

/-- The whole argument in one statement: the paper's hypotheses (the balance equations of p. 640 for every `v`, and
`H − E = K + C`) and kinetic energies `½ m v²` up to fourth order give `m₀ − m₁ = L/V²`. -/
theorem traegheit {V L φ m₀ m₁ E₀ E₁ : ℝ} {H₀ H₁ K₀ K₁ C : ℝ → ℝ} (hV : 0 < V)
    (hE : E₀ = E₁ + (L / 2 + L / 2))
    (hH : ∀ v, H₀ v = H₁ v + (lstar V v (L / 2) φ + lstar V v (L / 2) (φ + π)))
    (hK₀ : ∀ v, H₀ v - E₀ = K₀ v + C v) (hK₁ : ∀ v, H₁ v - E₁ = K₁ v + C v)
    (h₀ : (fun v => K₀ v - m₀ * v ^ 2 / 2) =O[𝓝 0] (fun v => v ^ 4))
    (h₁ : (fun v => K₁ v - m₁ * v ^ 2 / 2) =O[𝓝 0] (fun v => v ^ 4)) :
    m₀ - m₁ = L / V ^ 2 :=
  mass_decrease hV (fun v _ => kinetic_difference hE (hH v) (hK₀ v) (hK₁ v)) h₀ h₁

end Einstein1905.Traegheit
