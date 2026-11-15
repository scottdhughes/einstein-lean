import EinsteinFormal.Nov1915.Proofs10
import EinsteinFormal.Nov1915.Statements20

/-!
# Proofs of the statements for *Erklärung der Perihelbewegung des Merkur* (18 November 1915), pp. 838–839: the orbit

Proves `EinsteinFormal.Nov1915.Statements20`: an arc and an orbit of (11) exist for every parameter set that
`EqPhiInt`, `Eq12` and `Eq13` admit, so the perihelion integral of p. 838 and the advance (13) are those of an actual
solution of (11) and not only of a hypothetical one.

The construction inverts the integral. With P = `P11 A B α` and roots 0 ≤ α₁ < α₂ of P with α(α₁ + α₂) ≤ ¼ (the
hypotheses of `EqPhi`, bundled as `Adm`):
* `ang x = ∫_{α₁}^{x} dt/√P(t)` is the angle as a function of x = 1/r (the first display of p. 838 with its upper
  limit free). It is continuous on [α₁, α₂] (`eqPhi` gives the integrability), differentiable on (α₁, α₂) with
  derivative 1/√P > 0 (`eqFactor` gives P > 0 there), so strictly increasing from ang α₁ = 0 to L = ang α₂ > 0.
* `X0 = Function.invFunOn ang (Icc α₁ α₂)` is its inverse: for 0 ≤ φ ≤ L the intermediate value theorem gives an x in
  [α₁, α₂] with ang x = φ, and injectivity makes it the only one. X0 is strictly increasing on [0, L], X0 0 = α₁,
  X0 L = α₂, and on (0, L) it has the derivative (1/√P(X0 φ))⁻¹ = √P(X0 φ) by the inverse-function rule
  (`HasDerivAt.of_local_left_inverse`): (11) with the positive root.
* At the turning points the derivative must be 0 (the right side of (11) vanishes there), and the difficulty is that
  1/√P is unbounded at the roots. The mean value theorem for `ang` on [α₁, X0 φ] gives φ = (X0 φ − α₁)/√P(c) for some
  c between, and P(c) ≤ (α₂ − α₁)(c − α₁) (`Adm.le_left`: the factorization with its last factor ≤ 1) turns this into
  X0 φ − α₁ ≤ (α₂ − α₁) φ² (`Adm.X0_near_left`), so the slope from the aphelion is at most (α₂ − α₁) φ → 0. The same
  at the perihelion (`Adm.X0_near_right`).
* `Xc` holds X0 constant outside [0, L] (α₁ before, α₂ after); it has the two-sided derivative √P(Xc φ) at every φ
  (`Adm.Xc_hasDerivAt`, the one-sided limits of the slope joined by `HasDerivWithinAt.union`): the half-orbit of
  `HalfOrbitExists`, with φ₁ = 0 and φ₂ = L.
* `Xe φ = Xc |φ|` is the orbit of `OrbitExists` on [−L, L]: perihelion at ±L, aphelion at 0, derivative
  `Xe' = ±√P(Xe)` by the chain rule through |φ| away from 0, and at 0 by the little-o characterization of the
  derivative composed with |·| (both one-sided slopes vanish). For `Eq13`'s parameters, α₁ = 1/(a(1 + e)) and
  α₂ = 1/(a(1 − e)) give α(α₁ + α₂) = 2α/(a(1 − e²)) ≤ ¼.
* `AdvanceOfOrbit` is `orbitExists` fed to `eq13`.

In this construction φ₂ − φ₀ = 2L is twice the integral of p. 838, as `eqPhiInt` says of each half. Two `example`s at
the end feed `halfOrbitExists` to `eqPhiInt` and `orbitExists` to `eq13`, checking by unification that the conjuncts are
those statements' hypotheses. Everything but the three theorems named in `Statements20.lean`; the helper lemmas live in
the namespace `Adm`.
-/

namespace Einstein1915.Nov18

open Set Filter Topology Asymptotics

/-- The hypotheses of `EqPhi` on the parameters and the roots, bundled. -/
structure Adm (A B α α₁ α₂ : ℝ) : Prop where
  hα : 0 < α
  h1 : 0 ≤ α₁
  h12 : α₁ < α₂
  r1 : P11 A B α α₁ = 0
  r2 : P11 A B α α₂ = 0
  hu : α * (α₁ + α₂) ≤ 1 / 4

/-- The integrand of the first display of p. 838, 1/√P. -/
noncomputable def g11 (A B α : ℝ) (t : ℝ) : ℝ := 1 / Real.sqrt (P11 A B α t)

/-- The angle as a function of x = 1/r: ang(x) = ∫_{α₁}^{x} dt/√P(t) (the first display of p. 838 with the upper limit
free; at x = α₂ it is the display). -/
noncomputable def ang (A B α α₁ : ℝ) (x : ℝ) : ℝ := ∫ t in α₁..x, g11 A B α t

/-- The inverse of `ang` on [α₁, α₂]: the x with ang(x) = φ, for 0 ≤ φ ≤ ang(α₂). -/
noncomputable def X0 (A B α α₁ α₂ : ℝ) (φ : ℝ) : ℝ := Function.invFunOn (ang A B α α₁) (Icc α₁ α₂) φ

/-- The half-orbit, held constant outside [0, ang(α₂)]: α₁ before 0, `X0` between, α₂ after. -/
noncomputable def Xc (A B α α₁ α₂ : ℝ) (φ : ℝ) : ℝ :=
  X0 A B α α₁ α₂ (max 0 (min φ (ang A B α α₁ α₂)))

/-- The orbit, the even extension of the half-orbit: perihelion at ±ang(α₂), aphelion at 0. -/
noncomputable def Xe (A B α α₁ α₂ : ℝ) (φ : ℝ) : ℝ := Xc A B α α₁ α₂ |φ|

/-- The derivative of `Xe`: −√P(X) before the aphelion, +√P(X) after. -/
noncomputable def Xe' (A B α α₁ α₂ : ℝ) (φ : ℝ) : ℝ :=
  (if 0 ≤ φ then 1 else -1) * Real.sqrt (P11 A B α (Xe A B α α₁ α₂ φ))

theorem continuous_P11 (A B α : ℝ) : Continuous (P11 A B α) := by
  unfold P11; fun_prop

theorem measurable_g11 (A B α : ℝ) : Measurable (g11 A B α) := by
  unfold g11 P11; fun_prop

section Adm
variable {A B α α₁ α₂ : ℝ} (h : Adm A B α α₁ α₂)
include h

theorem Adm.factor (t : ℝ) :
    P11 A B α t = (t - α₁) * (α₂ - t) * (1 - α * (α₁ + α₂) - α * t) := by
  rw [(eqFactor A B α α₁ α₂ h.h12.ne h.r1 h.r2).1 t]
  ring

theorem Adm.pos {t : ℝ} (ht1 : α₁ < t) (ht2 : t < α₂) : 0 < P11 A B α t :=
  ((eqFactor A B α α₁ α₂ h.h12.ne h.r1 h.r2).2.2 h.hα h.h1 h.h12 h.hu).2 t ht1 ht2

/-- The last factor lies in [½, 1] on [α₁, α₂]. -/
theorem Adm.last_factor {t : ℝ} (ht1 : α₁ ≤ t) (ht2 : t ≤ α₂) :
    1 / 2 ≤ 1 - α * (α₁ + α₂) - α * t ∧ 1 - α * (α₁ + α₂) - α * t ≤ 1 := by
  have h0 : 0 ≤ α * t := mul_nonneg h.hα.le (h.h1.trans ht1)
  have h2 : α * t ≤ α * (α₁ + α₂) := by nlinarith [h.hα, h.h1]
  constructor <;> nlinarith [h.hu]

theorem Adm.nonneg {t : ℝ} (ht1 : α₁ ≤ t) (ht2 : t ≤ α₂) : 0 ≤ P11 A B α t := by
  rw [h.factor t]
  have := (h.last_factor ht1 ht2).1
  have h1 : 0 ≤ t - α₁ := by linarith
  have h2 : 0 ≤ α₂ - t := by linarith
  positivity

/-- P(t) ≤ (α₂ − α₁)(t − α₁) on [α₁, α₂]: the bound that makes the turning point at α₁ a point of zero slope. -/
theorem Adm.le_left {t : ℝ} (ht1 : α₁ ≤ t) (ht2 : t ≤ α₂) :
    P11 A B α t ≤ (α₂ - α₁) * (t - α₁) := by
  rw [h.factor t]
  have hl := h.last_factor ht1 ht2
  have h1 : 0 ≤ t - α₁ := by linarith
  have h2 : 0 ≤ α₂ - t := by linarith
  nlinarith [mul_nonneg h1 h2]

theorem Adm.le_right {t : ℝ} (ht1 : α₁ ≤ t) (ht2 : t ≤ α₂) :
    P11 A B α t ≤ (α₂ - α₁) * (α₂ - t) := by
  rw [h.factor t]
  have hl := h.last_factor ht1 ht2
  have h1 : 0 ≤ t - α₁ := by linarith
  have h2 : 0 ≤ α₂ - t := by linarith
  nlinarith [mul_nonneg h1 h2]

theorem Adm.integrable : IntervalIntegrable (g11 A B α) MeasureTheory.volume α₁ α₂ :=
  (eqPhi A B α α₁ α₂ h.hα h.h1 h.h12 h.r1 h.r2 h.hu).1

theorem Adm.continuousAt_g11 {t : ℝ} (ht1 : α₁ < t) (ht2 : t < α₂) :
    ContinuousAt (g11 A B α) t := by
  have hp : 0 < P11 A B α t := h.pos ht1 ht2
  have hs : ContinuousAt (fun t => Real.sqrt (P11 A B α t)) t :=
    Real.continuous_sqrt.continuousAt.comp (continuous_P11 A B α).continuousAt
  have hne : Real.sqrt (P11 A B α t) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  exact continuousAt_const.div hs hne

theorem Adm.g11_pos {t : ℝ} (ht1 : α₁ < t) (ht2 : t < α₂) : 0 < g11 A B α t := by
  unfold g11
  exact one_div_pos.2 (Real.sqrt_pos.2 (h.pos ht1 ht2))

theorem Adm.ang_continuousOn : ContinuousOn (ang A B α α₁) (Icc α₁ α₂) := by
  have := intervalIntegral.continuousOn_primitive_interval' h.integrable
    (left_mem_uIcc (a := α₁) (b := α₂))
  rwa [uIcc_of_le h.h12.le] at this

theorem Adm.ang_hasDerivAt {x : ℝ} (hx1 : α₁ < x) (hx2 : x < α₂) :
    HasDerivAt (ang A B α α₁) (g11 A B α x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact h.integrable.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hx1.le hx2.le))
  · exact (measurable_g11 A B α).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact h.continuousAt_g11 hx1 hx2

theorem Adm.ang_strictMono : StrictMonoOn (ang A B α α₁) (Icc α₁ α₂) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc α₁ α₂) h.ang_continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(h.ang_hasDerivAt hx.1 hx.2).deriv]
  exact h.g11_pos hx.1 hx.2

theorem Adm.ang_mono : MonotoneOn (ang A B α α₁) (Icc α₁ α₂) := h.ang_strictMono.monotoneOn

omit h in
theorem ang_left : ang A B α α₁ α₁ = 0 := by
  simp [ang]

theorem Adm.ang_pos : 0 < ang A B α α₁ α₂ := by
  rw [← ang_left (A := A) (B := B) (α := α) (α₁ := α₁)]
  exact h.ang_strictMono (left_mem_Icc.2 h.h12.le) (right_mem_Icc.2 h.h12.le) h.h12

theorem Adm.ang_mem {x : ℝ} (hx : x ∈ Icc α₁ α₂) : ang A B α α₁ x ∈ Icc 0 (ang A B α α₁ α₂) := by
  rw [← ang_left (A := A) (B := B) (α := α) (α₁ := α₁)]
  exact ⟨h.ang_mono (left_mem_Icc.2 h.h12.le) hx hx.1, h.ang_mono hx (right_mem_Icc.2 h.h12.le) hx.2⟩

/-! ### The inverse `X0` on [0, ang(α₂)] -/

theorem Adm.exists_preimage {φ : ℝ} (h0 : 0 ≤ φ) (hL : φ ≤ ang A B α α₁ α₂) :
    ∃ x ∈ Icc α₁ α₂, ang A B α α₁ x = φ := by
  have := intermediate_value_Icc h.h12.le h.ang_continuousOn
  rw [ang_left] at this
  exact this ⟨h0, hL⟩

theorem Adm.X0_mem {φ : ℝ} (h0 : 0 ≤ φ) (hL : φ ≤ ang A B α α₁ α₂) :
    X0 A B α α₁ α₂ φ ∈ Icc α₁ α₂ :=
  Function.invFunOn_mem (h.exists_preimage h0 hL)

theorem Adm.ang_X0 {φ : ℝ} (h0 : 0 ≤ φ) (hL : φ ≤ ang A B α α₁ α₂) :
    ang A B α α₁ (X0 A B α α₁ α₂ φ) = φ :=
  Function.invFunOn_eq (h.exists_preimage h0 hL)

theorem Adm.X0_ang {x : ℝ} (hx : x ∈ Icc α₁ α₂) : X0 A B α α₁ α₂ (ang A B α α₁ x) = x := by
  have hm := h.ang_mem hx
  exact h.ang_strictMono.injOn (h.X0_mem hm.1 hm.2) hx (h.ang_X0 hm.1 hm.2)

theorem Adm.X0_zero : X0 A B α α₁ α₂ 0 = α₁ := by
  have := h.X0_ang (left_mem_Icc.2 h.h12.le)
  rwa [ang_left] at this

theorem Adm.X0_top : X0 A B α α₁ α₂ (ang A B α α₁ α₂) = α₂ :=
  h.X0_ang (right_mem_Icc.2 h.h12.le)

theorem Adm.X0_strictMono : StrictMonoOn (X0 A B α α₁ α₂) (Icc 0 (ang A B α α₁ α₂)) := by
  intro φ hφ ψ hψ hlt
  apply (h.ang_strictMono.lt_iff_lt (h.X0_mem hφ.1 hφ.2) (h.X0_mem hψ.1 hψ.2)).1
  rwa [h.ang_X0 hφ.1 hφ.2, h.ang_X0 hψ.1 hψ.2]

theorem Adm.X0_mem_Ioo {φ : ℝ} (h0 : 0 < φ) (hL : φ < ang A B α α₁ α₂) :
    X0 A B α α₁ α₂ φ ∈ Ioo α₁ α₂ := by
  constructor
  · have := h.X0_strictMono (left_mem_Icc.2 h.ang_pos.le) ⟨h0.le, hL.le⟩ h0
    rwa [h.X0_zero] at this
  · have := h.X0_strictMono ⟨h0.le, hL.le⟩ (right_mem_Icc.2 h.ang_pos.le) hL
    rwa [h.X0_top] at this

theorem Adm.X0_continuousAt {φ : ℝ} (h0 : 0 < φ) (hL : φ < ang A B α α₁ α₂) :
    ContinuousAt (X0 A B α α₁ α₂) φ := by
  apply h.X0_strictMono.continuousAt_of_image_mem_nhds (Icc_mem_nhds h0 hL)
  apply mem_of_superset (Icc_mem_nhds (h.X0_mem_Ioo h0 hL).1 (h.X0_mem_Ioo h0 hL).2)
  intro x hx
  exact ⟨ang A B α α₁ x, h.ang_mem hx, h.X0_ang hx⟩

/-- The derivative of the inverse on the open interval: dx/dφ = √P(x), i.e. (11) with the positive root. -/
theorem Adm.X0_hasDerivAt {φ : ℝ} (h0 : 0 < φ) (hL : φ < ang A B α α₁ α₂) :
    HasDerivAt (X0 A B α α₁ α₂) (Real.sqrt (P11 A B α (X0 A B α α₁ α₂ φ))) φ := by
  have hx := h.X0_mem_Ioo h0 hL
  have hd := h.ang_hasDerivAt hx.1 hx.2
  have hne : g11 A B α (X0 A B α α₁ α₂ φ) ≠ 0 := (h.g11_pos hx.1 hx.2).ne'
  have hfg : ∀ᶠ y in 𝓝 φ, ang A B α α₁ (X0 A B α α₁ α₂ y) = y :=
    eventually_of_mem (Icc_mem_nhds h0 hL) (fun y hy => h.ang_X0 hy.1 hy.2)
  have := HasDerivAt.of_local_left_inverse (h.X0_continuousAt h0 hL) hd hne hfg
  convert this using 1
  simp [g11]

/-- Near the aphelion: X0(φ) − α₁ ≤ (α₂ − α₁) φ² for 0 < φ ≤ ang(α₂), by the mean value theorem for `ang` on
[α₁, X0 φ] and P(c) ≤ (α₂ − α₁)(c − α₁). -/
theorem Adm.X0_near_left {φ : ℝ} (h0 : 0 < φ) (hL : φ ≤ ang A B α α₁ α₂) :
    X0 A B α α₁ α₂ φ - α₁ ≤ (α₂ - α₁) * φ ^ 2 := by
  have hbm : X0 A B α α₁ α₂ φ ∈ Icc α₁ α₂ := h.X0_mem h0.le hL
  have hb1 : α₁ < X0 A B α α₁ α₂ φ := by
    have := h.X0_strictMono (left_mem_Icc.2 h.ang_pos.le) ⟨h0.le, hL⟩ h0
    rwa [h.X0_zero] at this
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (ang A B α α₁) (g11 A B α) hb1
    (h.ang_continuousOn.mono (Icc_subset_Icc le_rfl hbm.2))
    (fun x hx => h.ang_hasDerivAt hx.1 (hx.2.trans_le hbm.2))
  rw [h.ang_X0 h0.le hL, ang_left, sub_zero] at hcs
  have hPc : 0 < P11 A B α c := h.pos hc.1 (hc.2.trans_le hbm.2)
  have hsq : 0 < Real.sqrt (P11 A B α c) := Real.sqrt_pos.2 hPc
  have key : X0 A B α α₁ α₂ φ - α₁ = φ * Real.sqrt (P11 A B α c) := by
    unfold g11 at hcs
    have hne : X0 A B α α₁ α₂ φ - α₁ ≠ 0 := by linarith
    field_simp at hcs
    linarith
  have hC : 0 ≤ (α₂ - α₁) * (X0 A B α α₁ α₂ φ - α₁) := mul_nonneg (by linarith [h.h12]) (by linarith)
  have hle : Real.sqrt (P11 A B α c) ≤ Real.sqrt ((α₂ - α₁) * (X0 A B α α₁ α₂ φ - α₁)) := by
    apply Real.sqrt_le_sqrt
    calc P11 A B α c ≤ (α₂ - α₁) * (c - α₁) := h.le_left hc.1.le (hc.2.le.trans hbm.2)
      _ ≤ (α₂ - α₁) * (X0 A B α α₁ α₂ φ - α₁) := by nlinarith [hc.2, h.h12]
  have h1 : X0 A B α α₁ α₂ φ - α₁ ≤ φ * Real.sqrt ((α₂ - α₁) * (X0 A B α α₁ α₂ φ - α₁)) :=
    calc X0 A B α α₁ α₂ φ - α₁ = φ * Real.sqrt (P11 A B α c) := key
      _ ≤ φ * Real.sqrt ((α₂ - α₁) * (X0 A B α α₁ α₂ φ - α₁)) := mul_le_mul_of_nonneg_left hle h0.le
  have h2 : (X0 A B α α₁ α₂ φ - α₁) ^ 2 ≤ φ ^ 2 * ((α₂ - α₁) * (X0 A B α α₁ α₂ φ - α₁)) := by
    calc (X0 A B α α₁ α₂ φ - α₁) ^ 2
        ≤ (φ * Real.sqrt ((α₂ - α₁) * (X0 A B α α₁ α₂ φ - α₁))) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = φ ^ 2 * ((α₂ - α₁) * (X0 A B α α₁ α₂ φ - α₁)) := by rw [mul_pow, Real.sq_sqrt hC]
  have h3 : (X0 A B α α₁ α₂ φ - α₁) * (X0 A B α α₁ α₂ φ - α₁)
      ≤ (X0 A B α α₁ α₂ φ - α₁) * ((α₂ - α₁) * φ ^ 2) := by nlinarith [h2]
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- Near the perihelion: α₂ − X0(φ) ≤ (α₂ − α₁)(ang(α₂) − φ)² for 0 ≤ φ < ang(α₂). -/
theorem Adm.X0_near_right {φ : ℝ} (h0 : 0 ≤ φ) (hL : φ < ang A B α α₁ α₂) :
    α₂ - X0 A B α α₁ α₂ φ ≤ (α₂ - α₁) * (ang A B α α₁ α₂ - φ) ^ 2 := by
  have hbm : X0 A B α α₁ α₂ φ ∈ Icc α₁ α₂ := h.X0_mem h0 hL.le
  have hb2 : X0 A B α α₁ α₂ φ < α₂ := by
    have := h.X0_strictMono ⟨h0, hL.le⟩ (right_mem_Icc.2 h.ang_pos.le) hL
    rwa [h.X0_top] at this
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (ang A B α α₁) (g11 A B α) hb2
    (h.ang_continuousOn.mono (Icc_subset_Icc hbm.1 le_rfl))
    (fun x hx => h.ang_hasDerivAt (hbm.1.trans_lt hx.1) hx.2)
  rw [h.ang_X0 h0 hL.le] at hcs
  have hPc : 0 < P11 A B α c := h.pos (hbm.1.trans_lt hc.1) hc.2
  have hsq : 0 < Real.sqrt (P11 A B α c) := Real.sqrt_pos.2 hPc
  have hLφ : 0 < ang A B α α₁ α₂ - φ := by linarith
  have key : α₂ - X0 A B α α₁ α₂ φ = (ang A B α α₁ α₂ - φ) * Real.sqrt (P11 A B α c) := by
    unfold g11 at hcs
    have hne : α₂ - X0 A B α α₁ α₂ φ ≠ 0 := by linarith
    field_simp at hcs
    linarith
  have hC : 0 ≤ (α₂ - α₁) * (α₂ - X0 A B α α₁ α₂ φ) := mul_nonneg (by linarith [h.h12]) (by linarith)
  have hle : Real.sqrt (P11 A B α c) ≤ Real.sqrt ((α₂ - α₁) * (α₂ - X0 A B α α₁ α₂ φ)) := by
    apply Real.sqrt_le_sqrt
    calc P11 A B α c ≤ (α₂ - α₁) * (α₂ - c) := h.le_right (hbm.1.trans hc.1.le) hc.2.le
      _ ≤ (α₂ - α₁) * (α₂ - X0 A B α α₁ α₂ φ) := by nlinarith [hc.1, h.h12]
  have h1 : α₂ - X0 A B α α₁ α₂ φ
      ≤ (ang A B α α₁ α₂ - φ) * Real.sqrt ((α₂ - α₁) * (α₂ - X0 A B α α₁ α₂ φ)) :=
    calc α₂ - X0 A B α α₁ α₂ φ = (ang A B α α₁ α₂ - φ) * Real.sqrt (P11 A B α c) := key
      _ ≤ (ang A B α α₁ α₂ - φ) * Real.sqrt ((α₂ - α₁) * (α₂ - X0 A B α α₁ α₂ φ)) :=
          mul_le_mul_of_nonneg_left hle hLφ.le
  have h2 : (α₂ - X0 A B α α₁ α₂ φ) ^ 2
      ≤ (ang A B α α₁ α₂ - φ) ^ 2 * ((α₂ - α₁) * (α₂ - X0 A B α α₁ α₂ φ)) := by
    calc (α₂ - X0 A B α α₁ α₂ φ) ^ 2
        ≤ ((ang A B α α₁ α₂ - φ) * Real.sqrt ((α₂ - α₁) * (α₂ - X0 A B α α₁ α₂ φ))) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = (ang A B α α₁ α₂ - φ) ^ 2 * ((α₂ - α₁) * (α₂ - X0 A B α α₁ α₂ φ)) := by
          rw [mul_pow, Real.sq_sqrt hC]
  have h3 : (α₂ - X0 A B α α₁ α₂ φ) * (α₂ - X0 A B α α₁ α₂ φ)
      ≤ (α₂ - X0 A B α α₁ α₂ φ) * ((α₂ - α₁) * (ang A B α α₁ α₂ - φ) ^ 2) := by nlinarith [h2]
  exact le_of_mul_le_mul_left h3 (by linarith)

/-! ### The half-orbit `Xc` -/

omit h in
theorem Xc_eq {φ : ℝ} (h0 : 0 ≤ φ) (hL : φ ≤ ang A B α α₁ α₂) :
    Xc A B α α₁ α₂ φ = X0 A B α α₁ α₂ φ := by
  simp only [Xc]
  rw [min_eq_left hL, max_eq_right h0]

theorem Adm.Xc_left {φ : ℝ} (h0 : φ ≤ 0) : Xc A B α α₁ α₂ φ = α₁ := by
  have : max 0 (min φ (ang A B α α₁ α₂)) = 0 := max_eq_left ((min_le_left _ _).trans h0)
  simp only [Xc]
  rw [this, h.X0_zero]

theorem Adm.Xc_right {φ : ℝ} (hL : ang A B α α₁ α₂ ≤ φ) : Xc A B α α₁ α₂ φ = α₂ := by
  have : max 0 (min φ (ang A B α α₁ α₂)) = ang A B α α₁ α₂ := by
    rw [min_eq_right hL, max_eq_right h.ang_pos.le]
  simp only [Xc]
  rw [this, h.X0_top]

theorem Adm.Xc_mem (φ : ℝ) : Xc A B α α₁ α₂ φ ∈ Icc α₁ α₂ := by
  simp only [Xc]
  exact h.X0_mem (le_max_left _ _) (max_le h.ang_pos.le (min_le_right _ _))

theorem Adm.Xc_strictMono : StrictMonoOn (Xc A B α α₁ α₂) (Icc 0 (ang A B α α₁ α₂)) := by
  intro φ hφ ψ hψ hlt
  rw [Xc_eq hφ.1 hφ.2, Xc_eq hψ.1 hψ.2]
  exact h.X0_strictMono hφ hψ hlt

/-- The half-orbit has the derivative √P(Xc φ) at every φ: the inverse-function rule between the turning points,
the slope bounds `X0_near_left`/`X0_near_right` at them (where √P = 0 too), and a constant beyond them. -/
theorem Adm.Xc_hasDerivAt (φ : ℝ) :
    HasDerivAt (Xc A B α α₁ α₂) (Real.sqrt (P11 A B α (Xc A B α α₁ α₂ φ))) φ := by
  have hL : 0 < ang A B α α₁ α₂ := h.ang_pos
  rcases lt_trichotomy φ 0 with hφ | rfl | hφ
  · -- before the aphelion: constant α₁
    rw [h.Xc_left hφ.le, h.r1, Real.sqrt_zero]
    apply (hasDerivAt_const φ α₁).congr_of_eventuallyEq
    exact eventually_of_mem (Iio_mem_nhds hφ) (fun y hy => h.Xc_left (le_of_lt hy))
  · -- the aphelion
    rw [h.Xc_left le_rfl, h.r1, Real.sqrt_zero]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivWithinAt_const 0 (Iic 0) α₁).congr (fun y hy => h.Xc_left hy) (h.Xc_left le_rfl)
    · rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ))
        (h := fun y => (α₂ - α₁) * y) tendsto_const_nhds ?_ ?_ ?_
      · have : Tendsto (fun y : ℝ => (α₂ - α₁) * y) (𝓝 0) (𝓝 ((α₂ - α₁) * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hL] with y hy
        rw [slope_def_field, h.Xc_left le_rfl, Xc_eq hy.1.le hy.2.le, sub_zero]
        exact div_nonneg (by linarith [(h.X0_mem hy.1.le hy.2.le).1]) hy.1.le
      · filter_upwards [Ioo_mem_nhdsGT hL] with y hy
        rw [slope_def_field, h.Xc_left le_rfl, Xc_eq hy.1.le hy.2.le, sub_zero, div_le_iff₀ hy.1]
        have := h.X0_near_left hy.1 hy.2.le
        nlinarith [this]
  · rcases lt_trichotomy φ (ang A B α α₁ α₂) with hφL | rfl | hφL
    · -- between the turning points
      rw [Xc_eq hφ.le hφL.le]
      apply (h.X0_hasDerivAt hφ hφL).congr_of_eventuallyEq
      exact eventually_of_mem (Icc_mem_nhds hφ hφL) (fun y hy => Xc_eq hy.1 hy.2)
    · -- the perihelion
      rw [h.Xc_right le_rfl, h.r2, Real.sqrt_zero]
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := ang A B α α₁ α₂)]
      refine HasDerivWithinAt.union ?_ ?_
      · rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ))
          (h := fun y => (α₂ - α₁) * (ang A B α α₁ α₂ - y)) tendsto_const_nhds ?_ ?_ ?_
        · have : Tendsto (fun y : ℝ => (α₂ - α₁) * (ang A B α α₁ α₂ - y)) (𝓝 (ang A B α α₁ α₂))
              (𝓝 ((α₂ - α₁) * (ang A B α α₁ α₂ - ang A B α α₁ α₂))) :=
            (continuous_const.mul (continuous_const.sub continuous_id)).tendsto _
          rw [sub_self, mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT hL] with y hy
          rw [slope_def_field, h.Xc_right le_rfl, Xc_eq hy.1.le hy.2.le]
          exact div_nonneg_of_nonpos (by linarith [(h.X0_mem hy.1.le hy.2.le).2]) (by linarith [hy.2])
        · filter_upwards [Ioo_mem_nhdsLT hL] with y hy
          rw [slope_def_field, h.Xc_right le_rfl, Xc_eq hy.1.le hy.2.le, ← neg_div_neg_eq,
            neg_sub, neg_sub, div_le_iff₀ (by linarith [hy.2])]
          have := h.X0_near_right hy.1.le hy.2
          nlinarith [this]
      · exact (hasDerivWithinAt_const _ (Ici _) α₂).congr (fun y hy => h.Xc_right hy) (h.Xc_right le_rfl)
    · -- beyond the perihelion: constant α₂
      rw [h.Xc_right hφL.le, h.r2, Real.sqrt_zero]
      apply (hasDerivAt_const φ α₂).congr_of_eventuallyEq
      exact eventually_of_mem (Ioi_mem_nhds hφL) (fun y hy => h.Xc_right (le_of_lt hy))

theorem Adm.Xc_sq (φ : ℝ) : Real.sqrt (P11 A B α (Xc A B α α₁ α₂ φ)) ^ 2 = P11 A B α (Xc A B α α₁ α₂ φ) :=
  Real.sq_sqrt (h.nonneg (h.Xc_mem φ).1 (h.Xc_mem φ).2)

/-! ### The orbit `Xe` -/

theorem Adm.Xe_zero : Xe A B α α₁ α₂ 0 = α₁ := by
  simp only [Xe, abs_zero]; exact h.Xc_left le_rfl

theorem Adm.Xe_top : Xe A B α α₁ α₂ (ang A B α α₁ α₂) = α₂ := by
  simp only [Xe, abs_of_nonneg h.ang_pos.le]; exact h.Xc_right le_rfl

theorem Adm.Xe_bot : Xe A B α α₁ α₂ (-ang A B α α₁ α₂) = α₂ := by
  simp only [Xe, abs_neg, abs_of_nonneg h.ang_pos.le]; exact h.Xc_right le_rfl

theorem Adm.Xe_strictMono : StrictMonoOn (Xe A B α α₁ α₂) (Icc 0 (ang A B α α₁ α₂)) := by
  intro φ hφ ψ hψ hlt
  simp only [Xe, abs_of_nonneg hφ.1, abs_of_nonneg hψ.1]
  exact h.Xc_strictMono hφ hψ hlt

theorem Adm.Xe_strictAnti : StrictAntiOn (Xe A B α α₁ α₂) (Icc (-ang A B α α₁ α₂) 0) := by
  intro φ hφ ψ hψ hlt
  simp only [Xe, abs_of_nonpos hφ.2, abs_of_nonpos hψ.2]
  have h1 : -φ ∈ Icc 0 (ang A B α α₁ α₂) := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have h2 : -ψ ∈ Icc 0 (ang A B α α₁ α₂) := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
  exact h.Xc_strictMono h2 h1 (by linarith)

theorem Adm.Xe_mem (φ : ℝ) : Xe A B α α₁ α₂ φ ∈ Icc α₁ α₂ := h.Xc_mem _

theorem Adm.Xe'_sq (φ : ℝ) : Xe' A B α α₁ α₂ φ ^ 2 = P11 A B α (Xe A B α α₁ α₂ φ) := by
  simp only [Xe']
  rw [mul_pow, Real.sq_sqrt (h.nonneg (h.Xe_mem φ).1 (h.Xe_mem φ).2)]
  split_ifs <;> norm_num

/-- The orbit has the derivative `Xe'` everywhere: the chain rule through |φ| away from the aphelion, and at the
aphelion both one-sided slopes of the half-orbit vanish (`Xc_hasDerivAt` with √P(α₁) = 0, through |φ| by the
little-o characterization). -/
theorem Adm.Xe_hasDerivAt (φ : ℝ) : HasDerivAt (Xe A B α α₁ α₂) (Xe' A B α α₁ α₂ φ) φ := by
  rcases lt_trichotomy φ 0 with hφ | rfl | hφ
  · have := (h.Xc_hasDerivAt |φ|).comp φ (hasDerivAt_abs_neg hφ)
    have e : Xe' A B α α₁ α₂ φ = Real.sqrt (P11 A B α (Xc A B α α₁ α₂ |φ|)) * -1 := by
      simp only [Xe', Xe]
      split_ifs with hc
      · exact absurd hc (not_le.2 hφ)
      · ring
    rw [e]
    exact this
  · have h0 := h.Xc_hasDerivAt 0
    rw [h.Xc_left le_rfl, h.r1, Real.sqrt_zero] at h0
    have e : Xe' A B α α₁ α₂ 0 = 0 := by
      simp [Xe', h.Xe_zero, h.r1]
    rw [e, hasDerivAt_iff_isLittleO]
    rw [hasDerivAt_iff_isLittleO] at h0
    simp only [sub_zero, smul_zero] at h0 ⊢
    have habs : Tendsto (fun y : ℝ => |y|) (𝓝 0) (𝓝 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    have := h0.comp_tendsto habs
    simp only [Xe, abs_zero]
    refine this.trans_isBigO ?_
    exact isBigO_of_le _ (fun y => by simp [Real.norm_eq_abs])
  · have := (h.Xc_hasDerivAt |φ|).comp φ (hasDerivAt_abs_pos hφ)
    have e : Xe' A B α α₁ α₂ φ = Real.sqrt (P11 A B α (Xc A B α α₁ α₂ |φ|)) * 1 := by
      simp only [Xe', Xe]
      split_ifs with hc
      · ring
      · exact absurd hφ.le hc
    rw [e]
    exact this

end Adm

/-! ## The statements -/

theorem halfOrbitExists : HalfOrbitExists := by
  intro A B α α₁ α₂ hα h1 h12 r1 r2 hu
  have h : Adm A B α α₁ α₂ := ⟨hα, h1, h12, r1, r2, hu⟩
  exact ⟨0, ang A B α α₁ α₂, Xc A B α α₁ α₂, fun φ => Real.sqrt (P11 A B α (Xc A B α α₁ α₂ φ)), h.ang_pos,
    fun φ _ => h.Xc_hasDerivAt φ, fun φ _ => h.Xc_sq φ, h.Xc_strictMono, h.Xc_left le_rfl, h.Xc_right le_rfl⟩

theorem orbitExists : OrbitExists := by
  intro A B α a e hα ha he0 he1 r1 r2 hk
  have h1e : 0 < 1 - e := by linarith
  have h1e' : 0 < 1 + e := by linarith
  have h : Adm A B α (1 / (a * (1 + e))) (1 / (a * (1 - e))) := by
    refine ⟨hα, by positivity, ?_, r1, r2, ?_⟩
    · exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    · have hsum : 1 / (a * (1 + e)) + 1 / (a * (1 - e)) = 2 * (1 / (a * (1 - e ^ 2))) := by
        have : (1 - e ^ 2) = (1 - e) * (1 + e) := by ring
        rw [this]
        field_simp
        ring
      rw [hsum]
      have : α * (2 * (1 / (a * (1 - e ^ 2)))) = 2 * (α / (a * (1 - e ^ 2))) := by ring
      rw [this]; linarith
  refine ⟨-ang A B α (1 / (a * (1 + e))) (1 / (a * (1 - e))), 0,
    ang A B α (1 / (a * (1 + e))) (1 / (a * (1 - e))), Xe A B α _ _, Xe' A B α _ _,
    by linarith [h.ang_pos], h.ang_pos, fun φ _ => h.Xe_hasDerivAt φ, fun φ _ => h.Xe'_sq φ,
    h.Xe_strictAnti, h.Xe_strictMono, h.Xe_bot, h.Xe_zero, h.Xe_top⟩

theorem advanceOfOrbit : AdvanceOfOrbit := by
  intro A B α a e hα ha he0 he1 r1 r2 hk
  obtain ⟨φ₀, φ₁, φ₂, X, X', h01, h12, hd, hsq, hanti, hmono, h0, h1, h2⟩ :=
    orbitExists A B α a e hα ha he0 he1 r1 r2 hk
  obtain ⟨lo, hi⟩ := eq13 A B α a e φ₀ φ₁ φ₂ X X' hα ha he0 he1 r1 r2 hk h01 h12 hd hsq hanti hmono h0 h1 h2
  exact ⟨φ₀, φ₁, φ₂, X, X', h01, h12, hd, hsq, hanti, hmono, h0, h1, h2, lo, hi⟩

/-- The half-orbit meets every hypothesis of `EqPhiInt` (positivity of P between the roots from `eqFactor`). -/
example (A B α α₁ α₂ : ℝ) (hα : 0 < α) (h1 : 0 ≤ α₁) (h12 : α₁ < α₂) (r1 : P11 A B α α₁ = 0)
    (r2 : P11 A B α α₂ = 0) (hu : α * (α₁ + α₂) ≤ 1 / 4) : True := by
  obtain ⟨φ₁, φ₂, X, X', hlt, hd, hsq, hm, hX1, hX2⟩ := halfOrbitExists A B α α₁ α₂ hα h1 h12 r1 r2 hu
  have hpos := ((eqFactor A B α α₁ α₂ h12.ne r1 r2).2.2 hα h1 h12 hu).2
  have _ := eqPhiInt A B α α₁ α₂ φ₁ φ₂ X X' hlt h12 hd hsq hpos (Or.inl ⟨hm, hX1, hX2⟩)
  trivial

/-- The orbit meets every hypothesis of `Eq13`. -/
example (A B α a e : ℝ) (hα : 0 < α) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1)
    (r1 : P11 A B α (1 / (a * (1 + e))) = 0) (r2 : P11 A B α (1 / (a * (1 - e))) = 0)
    (hk : α / (a * (1 - e ^ 2)) ≤ 1 / 8) : True := by
  obtain ⟨φ₀, φ₁, φ₂, X, X', h01, h12, hd, hsq, hanti, hmono, h0, h1, h2⟩ :=
    orbitExists A B α a e hα ha he0 he1 r1 r2 hk
  have _ := eq13 A B α a e φ₀ φ₁ φ₂ X X' hα ha he0 he1 r1 r2 hk h01 h12 hd hsq hanti hmono h0 h1 h2
  trivial

/-! ## Two further lemmas -/

/-- The hypotheses of `HalfOrbitExists` admit α₁ = 0: α = 1, A = 0, B = 5/2 give P(x) = x(x − 1/5)(x − 4/5), roots 0 <
1/5 with α(0 + 1/5) ≤ ¼. At α₁ = 0 the "aphelion" is at infinite distance, a case the print's planet never meets. -/
theorem halfOrbit_admits_zero_root : ∃ A B α : ℝ, 0 < α ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 5 ∧ P11 A B α 0 = 0 ∧
    P11 A B α (1 / 5) = 0 ∧ α * (0 + 1 / 5) ≤ 1 / 4 :=
  ⟨0, 5 / 2, 1, one_pos, le_rfl, by norm_num, by norm_num [P11], by norm_num [P11], by norm_num⟩

example : True := by
  obtain ⟨A, B, α, hα, h1, h12, r1, r2, hu⟩ := halfOrbit_admits_zero_root
  have _ := halfOrbitExists A B α 0 (1 / 5) hα h1 h12 r1 r2 hu
  trivial

/-- The hypotheses of `OrbitExists` (and `Eq12`, `Eq13`) do not capture the print's "diejenigen Wurzeln …, welchen sehr
benachbarte Wurzeln derjenigen Gleichung entsprechen, die aus dieser durch Weglassen des letzten Gliedes entsteht": α =
1, A = −1/36, B = 20/9, a = 25/3, e = 1/5 meet every hypothesis (roots 1/10 and 3/20, k = ⅛), yet the equation without
the last term, 2A/B² + (α/B²)x − x² = 0, has no real root: its left side is negative for every x. -/
theorem orbit_hypotheses_without_newtonian_roots : ∃ A B α a e : ℝ, 0 < α ∧ 0 < a ∧ 0 < e ∧ e < 1 ∧
    P11 A B α (1 / (a * (1 + e))) = 0 ∧ P11 A B α (1 / (a * (1 - e))) = 0 ∧ α / (a * (1 - e ^ 2)) ≤ 1 / 8 ∧
    ∀ x : ℝ, 2 * A / B ^ 2 + α / B ^ 2 * x - x ^ 2 < 0 :=
  ⟨-1 / 36, 20 / 9, 1, 25 / 3, 1 / 5, one_pos, by norm_num, by norm_num, by norm_num, by norm_num [P11],
    by norm_num [P11], by norm_num, fun x => by nlinarith [sq_nonneg (x - 81 / 800)]⟩

example : True := by
  obtain ⟨A, B, α, a, e, hα, ha, he0, he1, r1, r2, hk, _⟩ := orbit_hypotheses_without_newtonian_roots
  have _ := orbitExists A B α a e hα ha he0 he1 r1 r2 hk
  trivial

end Einstein1915.Nov18
