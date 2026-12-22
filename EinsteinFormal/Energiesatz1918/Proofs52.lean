import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Energiesatz1918.Statements52
import EinsteinFormal.Nov1915.Proofs3
import EinsteinFormal.Nov1915.Proofs8
import EinsteinFormal.Grundlage1916.Proofs24
import EinsteinFormal.Grundlage1916.Proofs31

/-!
# Proofs for *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), § 4 and the Nachtrag, leg 52

The twelve Props of `Statements52.lean`. Lemmas of earlier legs are opened by name: leg 1's `pd_eq_of_eventuallyEq`,
`pd_const`, `pd_add`, `pd_sub`, `pd_mul`, `pd_neg`, `pd_const_mul`, `pd_sum`, `differentiableAt_inv`; leg 3's `ΓJ`,
`brJ`, `dlow`, `gd`, `ΓJ_symm`, `compatJ`, `canon`, `ΓJ_jet`, `gd_symm'`; leg 8's `xs`, `ee`, `pd_xs`, `pd_xs_mul`,
`differentiableAt_xs`, `pd_div_fun`, `pd_pow_fun`, `differentiableAt_div_fun`; leg 24's `gup_apply`, `inv_symm`; leg
27's `gup_symm`, `g_dgup`, `sqrtg_mul_self`, `sqrtg_pos`, `diff_sqrtg`, `sqrtg_log_deriv`; leg 28's `chr23_eq_chr`.

* Diagonal fields (`inv_diag`, `gup_diag`, `pd_diag`, `br_diag`, `chr23_diag`, `sqrtg_diag`): for g = diag(d), the
  bracket, the symbols and √−g in closed form.
* (17), (18) (`eq17`, `eq18`): the matter array in the two charts, the λ-part for every field.
* The chart (7) (`gPol_eq`, `pd_dP`, `chr23_pol`, `gup_pol`, `sqrtg_pol`, `Pbr_pol`, `gf_pol`, `gfd_pol`, `t2_pol`,
  `U16_pol`, `eq20`): on the open box 0 < ϑ₁, ϑ₂ < π, the bracket part of 𝔱 is (R/ϰ) times the array (20), entry by
  entry.
* The integrals over the ranges (8) (`Ipol_prod`, `Ipol_form`, `eq21`): J₄ = ρ₀V, with ρ₀V from the matter, ½ρ₀V from
  the λ-term, −½ρ₀V from the bracket part.
* (9) and conservation in the chart (7) (`Upol_00` … `Upol_zero`, `spat_pol`, `d3_pol`, `eq9_457`): (9) except for
  𝔘¹₁, whose value R sin ϑ₂/ϰ at ϑ₁ = 0 and π is the same at both ends; the divergence 0 at every interior point for
  λR² = 1.
* The chart of the Nachtrag (`eqSub459`, `eqFlux459`): the rotations keep the line element; 𝔘⁴_i = 0 identically, so
  the J_i vanish; the divergence 0 at every point.
* Integrals over ℝ³ (`JN_univ_radial`, `integrable_radial`, `JN_ball_radial`, `radial_K1`, `radial_K2`, `radial_ab`):
  the radial reduction ∫_{ℝ³} G(|ξ|²) = 4π ∫₀^∞ y² G(y²) and the two kernels ∫₀^∞ y²/w³ = πR³/2, ∫₀^∞ y⁴/w³ = 6πR⁵ with
  w = 1 + y²/4R², through arctangent antiderivatives.
* The energy of the world in the chart of the Nachtrag (`eqNachE459`, `eqBall459`, `nachLast459`): matter ρ₀V, λ-term
  ½ρ₀V, bracket part −(3/2)ρ₀V, so J₄ = 0 with every part integrable; the ball of radius r holds
  64πR²r³/(ϰ(4R² + r²)²), which tends to 0; the last sentence of the Nachtrag is false in its own chart.
* The stereographic chart (`stPhi_sphere`, `stPhi_inj`, `stPhi_surj`, `tendsto_stPhi`, `stPhi_fderiv`, `det_gNach`,
  `eqDs459`).
* (19a) (`alg19a`, `trace_compat`, `E_rep`, `eq19a_jet`, `eq19a_field`, `eq19a`): at a jet the variation of 𝔊* is the
  right side of (19a) against the variation, through the compatibility relation and its trace; along a C¹ field the
  jet of 𝔤 gives (g y)⁻¹ and the derivatives of g⁻¹, so the jet's symbols are the field's.
* Further lemmas: the two charts side by side, matter and λ-term alike in both (ρ₀V, ½ρ₀V), the bracket part −½ρ₀V
  against −(3/2)ρ₀V, so J₄ = ρ₀V against 0 with the whole difference in the bracket part (`two_charts`); and controls,
  each a statement that comes out the other way: (20) without (18) not conserved (`ctrl_no_t1`, `ctrl_no_t1_ne`), the
  (4,4) sign of (20) reversed giving 2ρ₀V (`ctrl_flip44`), a non-integrable function with Bochner integral 0 over ℝ³
  (`ctrl_junk`).

`#print axioms` of each of the twelve: `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option autoImplicit false

namespace Einstein1918.Energiesatz

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd br pd_eq_of_eventuallyEq pd_const pd_add pd_sub pd_mul pd_neg pd_const_mul pd_sum)
open Einstein1916.Grundlage (sqrtg chr23 gup gup_apply)

/-! ## Diagonal fields -/

theorem inv_diag {v : Fin 4 → ℝ} (hv : ∀ i, v i ≠ 0) : (Matrix.diagonal v)⁻¹ = Matrix.diagonal fun i => (v i)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp [hv]

theorem gup_diag {v : Fin 4 → ℝ} (hv : ∀ i, v i ≠ 0) (μ ν : Fin 4) :
    gup (Matrix.diagonal v) μ ν = if μ = ν then (v μ)⁻¹ else 0 := by
  rw [gup_apply, inv_diag hv, Matrix.diagonal_apply]
  by_cases h : μ = ν
  · subst h; simp
  · simp [h, Ne.symm h]

section Diag
variable (d : Pt → Fin 4 → ℝ)

theorem pd_diag (μ ν c : Fin 4) (y : Pt) :
    pd (fun z => Matrix.diagonal (d z) μ ν) c y = if μ = ν then pd (fun z => d z μ) c y else 0 := by
  by_cases h : μ = ν
  · subst h; simp
  · simp only [Matrix.diagonal_apply, h, ite_false]; exact pd_const 0 c

theorem br_diag (μ ν α : Fin 4) (y : Pt) :
    br (fun z => Matrix.diagonal (d z)) μ ν α y
      = 1 / 2 * ((if μ = α then pd (fun z => d z μ) ν y else 0) + (if ν = α then pd (fun z => d z ν) μ y else 0)
        - (if μ = ν then pd (fun z => d z μ) α y else 0)) := by
  simp only [br, pd_diag]

theorem chr23_diag {y : Pt} (hv : ∀ i, d y i ≠ 0) (μ ν τ : Fin 4) :
    chr23 (fun z => Matrix.diagonal (d z)) μ ν τ y = (d y τ)⁻¹ * br (fun z => Matrix.diagonal (d z)) μ ν τ y := by
  simp only [chr23, gup_diag hv]
  rw [Finset.sum_eq_single τ]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem sqrtg_diag (y : Pt) :
    sqrtg (fun z => Matrix.diagonal (d z)) y = Real.sqrt (-(d y 0 * d y 1 * d y 2 * d y 3)) := by
  simp [sqrtg, Matrix.det_diagonal, Fin.prod_univ_four]

end Diag

section PartA

/-! ## Eq17, Eq18 -/

theorem eq17 : Eq17 := by
  refine ⟨fun R ρ₀ x σ ν => ?_, fun R ρ₀ x σ ν => ?_, fun R x => ?_, fun R x => ?_⟩
  · fin_cases σ <;> fin_cases ν <;> simp [Tfr, arr17, gPol, uRest, Fin.sum_univ_four, Matrix.diagonal_apply] <;> ring
  · fin_cases σ <;> fin_cases ν <;> simp [Tfr, arr17, gNach, uRest, Fin.sum_univ_four, Matrix.diagonal_apply] <;> ring
  · simp [gPol, uRest, Fin.sum_univ_four, Matrix.diagonal_apply]
  · simp [gNach, uRest, Fin.sum_univ_four, Matrix.diagonal_apply]

theorem eq18 : Eq18 := by
  refine ⟨fun κ lam g y σ ν hκ => ?_, fun κ lam g y ν σ => ?_⟩
  · simp only [t1, GstarL, dl]
    fin_cases σ <;> fin_cases ν <;> simp [arr18] <;> field_simp
  · simp only [t19, t1, t2, Gstar]; ring

end PartA

section PartB

open Real

/-! ## Derivatives of functions of the coordinates -/

theorem pd_coordfun {F : ℝ → ℝ} {F' : ℝ} {x : Pt} {i : Fin 4} (hF : HasDerivAt F F' (x i)) (c : Fin 4) :
    pd (fun z : Pt => F (z i)) c x = if c = i then F' else 0 := by
  have h : HasFDerivAt (fun z : Pt => F (z i))
      (F' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x :=
    hF.comp_hasFDerivAt x (hasFDerivAt_apply i x)
  simp only [pd]
  rw [h.fderiv]
  by_cases hc : c = i
  · subst hc; simp
  · simp [hc, Pi.single_apply, Ne.symm hc]

theorem differentiableAt_coordfun {F : ℝ → ℝ} {F' : ℝ} {x : Pt} {i : Fin 4} (hF : HasDerivAt F F' (x i)) :
    DifferentiableAt ℝ (fun z : Pt => F (z i)) x :=
  (hF.comp_hasFDerivAt x (hasFDerivAt_apply i x)).differentiableAt

/-- A product A(x₁) B(x₂) (Einstein's indices). -/
theorem pd_prod01 {A B : ℝ → ℝ} {A' B' : ℝ} {x : Pt} (hA : HasDerivAt A A' (x 0)) (hB : HasDerivAt B B' (x 1))
    (c : Fin 4) :
    pd (fun z : Pt => A (z 0) * B (z 1)) c x = (if c = 0 then A' * B (x 1) else 0) + (if c = 1 then A (x 0) * B' else 0) := by
  rw [pd_mul (differentiableAt_coordfun hA) (differentiableAt_coordfun hB), pd_coordfun hA, pd_coordfun hB]
  fin_cases c <;> simp <;> ring

/-! ## The chart (7) -/

/-- The diagonal of (7). -/
noncomputable def dP (R : ℝ) (x : Pt) : Fin 4 → ℝ :=
  ![-R ^ 2, -R ^ 2 * Real.sin (x 0) ^ 2, -R ^ 2 * Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2, 1]

theorem gPol_eq (R : ℝ) : gPol R = fun z => Matrix.diagonal (dP R z) := rfl

/-- ∂(dP i)/∂x_c, the entry [i][c]. -/
noncomputable def pdP (R : ℝ) (x : Pt) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0],
    ![-R ^ 2 * (2 * Real.sin (x 0) * Real.cos (x 0)), 0, 0, 0],
    ![-R ^ 2 * (2 * Real.sin (x 0) * Real.cos (x 0)) * Real.sin (x 1) ^ 2,
      -R ^ 2 * Real.sin (x 0) ^ 2 * (2 * Real.sin (x 1) * Real.cos (x 1)), 0, 0],
    ![0, 0, 0, 0]]

theorem hasDerivAt_sin_sq (t : ℝ) : HasDerivAt (fun s => Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t := by
  have h := (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)
  have e : (fun s => Real.sin s ^ 2) = fun s => Real.sin s * Real.sin s := by funext s; ring
  rw [e]; convert h using 1; ring

theorem pd_dP (R : ℝ) (x : Pt) (i c : Fin 4) : pd (fun z => dP R z i) c x = pdP R x i c := by
  fin_cases i
  · change pd (fun _ => -R ^ 2) c x = _
    rw [pd_const]; fin_cases c <;> rfl
  · change pd (fun z => -R ^ 2 * Real.sin (z 0) ^ 2) c x = _
    have h := pd_prod01 (A := fun s => -R ^ 2 * Real.sin s ^ 2) (B := fun _ => (1 : ℝ)) (x := x)
      ((hasDerivAt_sin_sq (x 0)).const_mul (-R ^ 2)) (hasDerivAt_const (x 1) 1) c
    simp only [mul_one, mul_zero] at h
    rw [h]; fin_cases c <;> simp [pdP]
  · change pd (fun z => -R ^ 2 * Real.sin (z 0) ^ 2 * Real.sin (z 1) ^ 2) c x = _
    have h := pd_prod01 (A := fun s => -R ^ 2 * Real.sin s ^ 2) (B := fun s => Real.sin s ^ 2) (x := x)
      ((hasDerivAt_sin_sq (x 0)).const_mul (-R ^ 2)) (hasDerivAt_sin_sq (x 1)) c
    rw [h]; fin_cases c <;> simp [pdP] <;> ring
  · change pd (fun _ => (1 : ℝ)) c x = _
    rw [pd_const]; fin_cases c <;> rfl

theorem dP_ne {R : ℝ} {x : Pt} (hR : R ≠ 0) (h0 : Real.sin (x 0) ≠ 0) (h1 : Real.sin (x 1) ≠ 0) (i : Fin 4) :
    dP R x i ≠ 0 := by
  fin_cases i <;> simp [dP, hR, h0, h1]

theorem chr23_pol {R : ℝ} {x : Pt} (hR : R ≠ 0) (h0 : Real.sin (x 0) ≠ 0) (h1 : Real.sin (x 1) ≠ 0) (μ ν τ : Fin 4) :
    chr23 (gPol R) μ ν τ x = (dP R x τ)⁻¹ * (1 / 2 * ((if μ = τ then pdP R x μ ν else 0)
      + (if ν = τ then pdP R x ν μ else 0) - (if μ = ν then pdP R x μ τ else 0))) := by
  rw [gPol_eq, chr23_diag _ (dP_ne hR h0 h1), br_diag]
  simp only [pd_dP]

theorem gup_pol {R : ℝ} {x : Pt} (hR : R ≠ 0) (h0 : Real.sin (x 0) ≠ 0) (h1 : Real.sin (x 1) ≠ 0) (μ ν : Fin 4) :
    gup (gPol R x) μ ν = if μ = ν then (dP R x μ)⁻¹ else 0 :=
  gup_diag (dP_ne hR h0 h1) μ ν

theorem sqrtg_pol {R : ℝ} {x : Pt} (hR : 0 < R) (h1 : 0 < Real.sin (x 1)) : sqrtg (gPol R) x = sgPol R x := by
  rw [gPol_eq, sqrtg_diag]
  have e : -(dP R x 0 * dP R x 1 * dP R x 2 * dP R x 3) = sgPol R x ^ 2 := by simp [dP, sgPol]; ring
  rw [e, Real.sqrt_sq]
  unfold sgPol; positivity

theorem Pbr_pol {R : ℝ} {x : Pt} (hR : R ≠ 0) (h0 : Real.sin (x 0) ≠ 0) (h1 : Real.sin (x 1) ≠ 0) :
    Pbr (gPol R) x = -2 * Real.cos (x 0) ^ 2 / (R ^ 2 * Real.sin (x 0) ^ 2) := by
  simp only [Pbr, gup_pol hR h0 h1, chr23_pol hR h0 h1]
  simp [Fin.sum_univ_four, pdP, dP]
  field_simp
  ring

/-- The open region of (8) in ϑ₁, ϑ₂. -/
def boxP : Set Pt := {z | 0 < z 0 ∧ z 0 < Real.pi ∧ 0 < z 1 ∧ z 1 < Real.pi}

theorem isOpen_boxP : IsOpen boxP := by
  have c0 : Continuous fun z : Pt => z 0 := continuous_apply 0
  have c1 : Continuous fun z : Pt => z 1 := continuous_apply 1
  exact (isOpen_lt continuous_const c0).and ((isOpen_lt c0 continuous_const).and
    ((isOpen_lt continuous_const c1).and (isOpen_lt c1 continuous_const)))

theorem boxP_sin {z : Pt} (hz : z ∈ boxP) : 0 < Real.sin (z 0) ∧ 0 < Real.sin (z 1) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2.1, Real.sin_pos_of_pos_of_lt_pi hz.2.2.1 hz.2.2.2⟩

/-- 𝔤^{μν} of (7) on the open region. -/
noncomputable def gfP (R : ℝ) (z : Pt) (μ ν : Fin 4) : ℝ :=
  if μ = ν then ![-R * Real.sin (z 0) ^ 2 * Real.sin (z 1), -R * Real.sin (z 1), -R * (Real.sin (z 1))⁻¹,
    R ^ 3 * Real.sin (z 0) ^ 2 * Real.sin (z 1)] μ else 0

theorem gf_pol {R : ℝ} (hR : 0 < R) {z : Pt} (hz : z ∈ boxP) (μ ν : Fin 4) : gf (gPol R) z μ ν = gfP R z μ ν := by
  obtain ⟨h0, h1⟩ := boxP_sin hz
  simp only [gf, sqrtg_pol hR h1, gup_pol hR.ne' h0.ne' h1.ne', gfP]
  fin_cases μ <;> fin_cases ν <;> simp [dP, sgPol] <;> field_simp <;> ring

/-- 𝔤^{μν}_σ of (7), the diagonal entry [μ][σ]. -/
noncomputable def gfdT (R : ℝ) (x : Pt) : Fin 4 → Fin 4 → ℝ :=
  ![![-R * (2 * Real.sin (x 0) * Real.cos (x 0)) * Real.sin (x 1), -R * Real.sin (x 0) ^ 2 * Real.cos (x 1), 0, 0],
    ![0, -R * Real.cos (x 1), 0, 0],
    ![0, -R * (-Real.cos (x 1) / Real.sin (x 1) ^ 2), 0, 0],
    ![R ^ 3 * (2 * Real.sin (x 0) * Real.cos (x 0)) * Real.sin (x 1), R ^ 3 * Real.sin (x 0) ^ 2 * Real.cos (x 1), 0, 0]]

theorem gfd_pol {R : ℝ} (hR : 0 < R) {x : Pt} (hx : x ∈ boxP) (σ μ ν : Fin 4) :
    gfd (gPol R) σ x μ ν = if μ = ν then gfdT R x μ σ else 0 := by
  obtain ⟨h0, h1⟩ := boxP_sin hx
  have hev : (fun z => gf (gPol R) z μ ν) =ᶠ[𝓝 x] fun z => gfP R z μ ν := by
    filter_upwards [isOpen_boxP.mem_nhds hx] with z hz using gf_pol hR hz μ ν
  rw [gfd, pd_eq_of_eventuallyEq hev]
  by_cases hμν : μ ≠ ν
  · simp only [gfP, hμν, ite_false, pd_const]
  push Not at hμν
  subst hμν
  fin_cases μ
  · change pd (fun z => (-R * Real.sin (z 0) ^ 2) * Real.sin (z 1)) σ x = _
    rw [pd_prod01 ((hasDerivAt_sin_sq (x 0)).const_mul (-R)) (Real.hasDerivAt_sin (x 1))]
    fin_cases σ <;> simp [gfdT] <;> ring
  · change pd (fun z => (fun _ => -R) (z 0) * Real.sin (z 1)) σ x = _
    rw [pd_prod01 (hasDerivAt_const (x 0) (-R)) (Real.hasDerivAt_sin (x 1))]
    fin_cases σ <;> simp [gfdT]
  · change pd (fun z => (fun s => -R * (Real.sin s)⁻¹) (z 1)) σ x = _
    have hF : HasDerivAt (fun s => -R * (Real.sin s)⁻¹) (-R * (-Real.cos (x 1) / Real.sin (x 1) ^ 2)) (x 1) :=
      ((Real.hasDerivAt_sin (x 1)).inv h1.ne').const_mul (-R)
    rw [pd_coordfun hF]
    fin_cases σ <;> simp [gfdT]
  · change pd (fun z => (R ^ 3 * Real.sin (z 0) ^ 2) * Real.sin (z 1)) σ x = _
    rw [pd_prod01 ((hasDerivAt_sin_sq (x 0)).const_mul (R ^ 3)) (Real.hasDerivAt_sin (x 1))]
    fin_cases σ <;> simp [gfdT] <;> ring

theorem t2_pol {κ R : ℝ} (hR : 0 < R) (hκ : κ ≠ 0) {x : Pt} (hx : x ∈ boxP) (σ ν : Fin 4) :
    κ / R * t2 κ (gPol R) ν σ x = arr20 x σ ν := by
  obtain ⟨h0, h1⟩ := boxP_sin hx
  simp only [t2, GstarP, dG19a, sqrtg_pol hR h1, Pbr_pol hR.ne' h0.ne' h1.ne', chr23_pol hR.ne' h0.ne' h1.ne',
    gfd_pol hR hx]
  fin_cases σ <;> fin_cases ν <;> simp [Fin.sum_univ_four, dl, pdP, dP, gfdT, arr20, sgPol] <;> field_simp <;> ring

theorem t19_eq (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (ν σ : Fin 4) :
    t19 κ lam g ν σ y = t1 κ lam g ν σ y + t2 κ g ν σ y := by
  simp only [t19, t1, t2, Gstar]; ring

theorem Tfr_pol (R ρ₀ : ℝ) (x : Pt) (σ ν : Fin 4) : Tfr (gPol R) uRest ρ₀ ν σ x = arr17 ρ₀ (sqrtg (gPol R) x) σ ν := by
  fin_cases σ <;> fin_cases ν <;> simp [Tfr, arr17, gPol, uRest, Fin.sum_univ_four, Matrix.diagonal_apply]; ring

theorem t1_eq (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (σ ν : Fin 4) (hκ : κ ≠ 0) :
    t1 κ lam g ν σ y = 1 / κ * arr18 lam (sqrtg g y) σ ν := by
  simp only [t1, GstarL, dl]
  fin_cases σ <;> fin_cases ν <;> simp [arr18] <;> field_simp

theorem U16_pol {κ lam ρ₀ R : ℝ} (hR : 0 < R) (hκ : κ ≠ 0) {x : Pt} (hx : x ∈ boxP) (σ ν : Fin 4) :
    U16 κ lam ρ₀ (gPol R) uRest ν σ x = Upol κ lam ρ₀ R x σ ν := by
  have h2 := t2_pol hR hκ hx σ ν
  have h2' : t2 κ (gPol R) ν σ x = R / κ * arr20 x σ ν := by
    rw [← h2]; field_simp
  simp only [U16, Tfr_pol, t1_eq κ lam _ x σ ν hκ, h2', Upol, sqrtg_pol hR (boxP_sin hx).2]

theorem eq20 : Eq20 := by
  intro κ lam ρ₀ R x hR hκ a0 a1 b0 b1
  have hx : x ∈ boxP := ⟨a0, a1, b0, b1⟩
  exact ⟨sqrtg_pol hR (boxP_sin hx).2, fun σ ν => t2_pol hR hκ hx σ ν, fun σ ν => U16_pol hR hκ hx σ ν⟩

/-! ## Integrals over the ranges (8) -/

theorem Ipol_congr {f g : Pt → ℝ} {t : ℝ} (h : ∀ x : Pt, x ∈ boxP → f x = g x) : Ipol f t = Ipol g t := by
  unfold Ipol
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
  exact intervalIntegral.integral_congr fun c _ => h _ ⟨ha.1, ha.2, hb.1, hb.2⟩

theorem Ipol_prod (A B : ℝ → ℝ) (t : ℝ) :
    Ipol (fun x => A (x 0) * B (x 1)) t
      = 2 * Real.pi * ((∫ a in (0 : ℝ)..Real.pi, A a) * ∫ b in (0 : ℝ)..Real.pi, B b) := by
  unfold Ipol
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  simp_rw [← mul_assoc, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul]

theorem int_sin_sq_pi : ∫ a in (0 : ℝ)..Real.pi, Real.sin a ^ 2 = Real.pi / 2 := by
  rw [integral_sin_sq]; simp

theorem int_cos_sq_pi : ∫ a in (0 : ℝ)..Real.pi, Real.cos a ^ 2 = Real.pi / 2 := by
  rw [integral_cos_sq]; simp

theorem int_sin_pi : ∫ b in (0 : ℝ)..Real.pi, Real.sin b = 2 := by
  rw [integral_sin]; simp; norm_num

/-- ∫∫∫ (K₁ sin²ϑ₁ − K₂ cos²ϑ₁) sin ϑ₂ = 2π²(K₁ − K₂). -/
theorem Ipol_form (K1 K2 t : ℝ) :
    Ipol (fun x => (K1 * Real.sin (x 0) ^ 2 - K2 * Real.cos (x 0) ^ 2) * Real.sin (x 1)) t
      = 2 * Real.pi ^ 2 * (K1 - K2) := by
  rw [Ipol_prod (fun a => K1 * Real.sin a ^ 2 - K2 * Real.cos a ^ 2) Real.sin t]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_sin_sq_pi, int_cos_sq_pi, int_sin_pi]
  · ring
  · exact ((continuous_const.mul ((Real.continuous_sin).pow 2))).intervalIntegrable _ _
  · exact ((continuous_const.mul ((Real.continuous_cos).pow 2))).intervalIntegrable _ _

theorem eq21 : Eq21 := by
  intro κ lam ρ₀ R t hR hκ
  have hint : ∀ x : Pt, x ∈ boxP → U16 κ lam ρ₀ (gPol R) uRest 3 3 x
      = ρ₀ * sgPol R x + lam / κ * sgPol R x - R / κ * Real.cos (x 0) ^ 2 * Real.sin (x 1) := by
    intro x hx
    rw [U16_pol hR hκ.ne' hx]
    simp [Upol, arr17, arr18, arr20]; ring
  refine ⟨fun x a0 a1 b0 b1 => ?_, ?_, fun hl hr => ?_⟩
  · have hx : x ∈ boxP := ⟨a0, a1, b0, b1⟩
    rw [hint x hx, sqrtg_pol hR (boxP_sin hx).2]
  · exact Ipol_congr hint
  · have e1 : J4pol κ lam ρ₀ R t = Ipol (fun x => ((ρ₀ + lam / κ) * R ^ 3 * Real.sin (x 0) ^ 2
        - R / κ * Real.cos (x 0) ^ 2) * Real.sin (x 1)) t := by
      unfold J4pol
      refine Ipol_congr fun x hx => ?_
      rw [hint x hx]; simp only [sgPol]; ring
    have hlam : lam / κ = ρ₀ / 2 := hl
    have hRk : R / κ = ρ₀ / 2 * R ^ 3 := by
      rw [hr]; field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1, Ipol_form, hlam, hRk]; ring
    · have : Ipol (Tfr (gPol R) uRest ρ₀ 3 3) t = Ipol (fun x => (ρ₀ * R ^ 3 * Real.sin (x 0) ^ 2
          - 0 * Real.cos (x 0) ^ 2) * Real.sin (x 1)) t := by
        refine Ipol_congr fun x hx => ?_
        rw [Tfr_pol, sqrtg_pol hR (boxP_sin hx).2]; simp [arr17, sgPol]; ring
      rw [this, Ipol_form]; ring
    · have : Ipol (t19 κ lam (gPol R) 3 3) t = Ipol (fun x => (lam / κ * R ^ 3 * Real.sin (x 0) ^ 2
          - R / κ * Real.cos (x 0) ^ 2) * Real.sin (x 1)) t := by
        refine Ipol_congr fun x hx => ?_
        have h2 := t2_pol hR hκ.ne' hx 3 3
        have h2' : t2 κ (gPol R) 3 3 x = R / κ * arr20 x 3 3 := by rw [← h2]; field_simp
        rw [t19_eq, t1_eq κ lam _ x 3 3 hκ.ne', h2', sqrtg_pol hR (boxP_sin hx).2]
        simp [arr18, arr20, sgPol]; ring
      rw [this, Ipol_form, hlam, hRk]; ring
    · have : Ipol (t2 κ (gPol R) 3 3) t = Ipol (fun x => (0 * Real.sin (x 0) ^ 2
          - R / κ * Real.cos (x 0) ^ 2) * Real.sin (x 1)) t := by
        refine Ipol_congr fun x hx => ?_
        have h2 := t2_pol hR hκ.ne' hx 3 3
        have h2' : t2 κ (gPol R) 3 3 x = R / κ * arr20 x 3 3 := by rw [← h2]; field_simp
        rw [h2']; simp [arr20]; ring
      rw [this, Ipol_form, hRk]; ring

/-! ## (9), the integral of ∂𝔘¹₁/∂ϑ₁ and conservation in the chart (7) -/

noncomputable def cA (p q s : ℝ) : ℝ := p * Real.sin s ^ 2 + q * Real.cos s ^ 2

noncomputable def sc (k s : ℝ) : ℝ := k * Real.sin s * Real.cos s

theorem hasDerivAt_cos_sq (t : ℝ) : HasDerivAt (fun s => Real.cos s ^ 2) (-(2 * Real.cos t * Real.sin t)) t := by
  have h := (Real.hasDerivAt_cos t).mul (Real.hasDerivAt_cos t)
  have e : (fun s => Real.cos s ^ 2) = fun s => Real.cos s * Real.cos s := by funext s; ring
  rw [e]; convert h using 1; ring

theorem hasDerivAt_cA (p q t : ℝ) : HasDerivAt (cA p q) (2 * (p - q) * Real.sin t * Real.cos t) t := by
  have h := ((hasDerivAt_sin_sq t).const_mul p).add ((hasDerivAt_cos_sq t).const_mul q)
  have e : cA p q = fun s => p * Real.sin s ^ 2 + q * Real.cos s ^ 2 := rfl
  rw [e]; convert h using 1; ring

theorem hasDerivAt_sc (k t : ℝ) : HasDerivAt (sc k) (k * (Real.cos t ^ 2 - Real.sin t ^ 2)) t := by
  have h := ((Real.hasDerivAt_sin t).const_mul k).mul (Real.hasDerivAt_cos t)
  have e : sc k = fun s => k * Real.sin s * Real.cos s := rfl
  rw [e]; convert h using 1; ring

section UpolEntries

variable (κ lam ρ₀ R : ℝ)

theorem Upol_00 : (fun z => Upol κ lam ρ₀ R z 0 0) = fun z => cA (lam * R ^ 3 / κ) (R / κ) (z 0) * Real.sin (z 1) := by
  funext z; simp [Upol, arr17, arr18, arr20, sgPol, cA]; ring

theorem Upol_10 : (fun z => Upol κ lam ρ₀ R z 1 0) = fun z => sc (R / κ) (z 0) * Real.cos (z 1) := by
  funext z; simp [Upol, arr17, arr18, arr20, sc]; ring

theorem Upol_11 : (fun z => Upol κ lam ρ₀ R z 1 1) = fun z => cA (lam * R ^ 3 / κ) (-(R / κ)) (z 0) * Real.sin (z 1) := by
  funext z; simp [Upol, arr17, arr18, arr20, sgPol, cA]; ring

theorem Upol_22 : (fun z => Upol κ lam ρ₀ R z 2 2) = fun z => cA (lam * R ^ 3 / κ) (-(R / κ)) (z 0) * Real.sin (z 1) := by
  funext z; simp [Upol, arr17, arr18, arr20, sgPol, cA]; ring

theorem Upol_33 : (fun z => Upol κ lam ρ₀ R z 3 3)
    = fun z => cA ((ρ₀ + lam / κ) * R ^ 3) (-(R / κ)) (z 0) * Real.sin (z 1) := by
  funext z; simp [Upol, arr17, arr18, arr20, sgPol, cA]; ring

theorem Upol_zero (σ ν : Fin 4) (h : σ ≠ ν ∧ ¬(σ = 1 ∧ ν = 0)) : (fun z => Upol κ lam ρ₀ R z σ ν) = fun _ => 0 := by
  funext z; revert h; fin_cases σ <;> fin_cases ν <;> simp [Upol, arr17, arr18, arr20]

end UpolEntries

theorem pdA (p q : ℝ) (x : Pt) (c : Fin 4) :
    pd (fun z => cA p q (z 0) * Real.sin (z 1)) c x
      = (if c = 0 then 2 * (p - q) * Real.sin (x 0) * Real.cos (x 0) * Real.sin (x 1) else 0)
        + (if c = 1 then cA p q (x 0) * Real.cos (x 1) else 0) :=
  pd_prod01 (hasDerivAt_cA p q (x 0)) (Real.hasDerivAt_sin (x 1)) c

theorem pdS (k : ℝ) (x : Pt) (c : Fin 4) :
    pd (fun z => sc k (z 0) * Real.cos (z 1)) c x
      = (if c = 0 then k * (Real.cos (x 0) ^ 2 - Real.sin (x 0) ^ 2) * Real.cos (x 1) else 0)
        + (if c = 1 then sc k (x 0) * -Real.sin (x 1) else 0) :=
  pd_prod01 (hasDerivAt_sc k (x 0)) (Real.hasDerivAt_cos (x 1)) c

theorem d3_pol (κ lam ρ₀ R : ℝ) (x : Pt) (σ : Fin 4) : pd (fun z => Upol κ lam ρ₀ R z σ 3) 3 x = 0 := by
  fin_cases σ
  · show pd (fun z => Upol κ lam ρ₀ R z 0 3) 3 x = 0
    rw [Upol_zero κ lam ρ₀ R 0 3 (by decide), pd_const]
  · show pd (fun z => Upol κ lam ρ₀ R z 1 3) 3 x = 0
    rw [Upol_zero κ lam ρ₀ R 1 3 (by decide), pd_const]
  · show pd (fun z => Upol κ lam ρ₀ R z 2 3) 3 x = 0
    rw [Upol_zero κ lam ρ₀ R 2 3 (by decide), pd_const]
  · show pd (fun z => Upol κ lam ρ₀ R z 3 3) 3 x = 0
    rw [Upol_33, pdA, if_neg (by decide), if_neg (by decide), add_zero]

theorem spat_pol {κ lam ρ₀ R : ℝ} (hp : lam * R ^ 3 / κ = R / κ) (x : Pt) (σ : Fin 4) :
    pd (fun z => Upol κ lam ρ₀ R z σ 0) 0 x + pd (fun z => Upol κ lam ρ₀ R z σ 1) 1 x
      + pd (fun z => Upol κ lam ρ₀ R z σ 2) 2 x = 0 := by
  fin_cases σ
  · show pd (fun z => Upol κ lam ρ₀ R z 0 0) 0 x + pd (fun z => Upol κ lam ρ₀ R z 0 1) 1 x
      + pd (fun z => Upol κ lam ρ₀ R z 0 2) 2 x = 0
    rw [Upol_00, Upol_zero κ lam ρ₀ R 0 1 (by decide), Upol_zero κ lam ρ₀ R 0 2 (by decide), pd_const, pd_const,
      pdA, if_pos rfl, if_neg (by decide), hp]; ring
  · show pd (fun z => Upol κ lam ρ₀ R z 1 0) 0 x + pd (fun z => Upol κ lam ρ₀ R z 1 1) 1 x
      + pd (fun z => Upol κ lam ρ₀ R z 1 2) 2 x = 0
    rw [Upol_10, Upol_11, Upol_zero κ lam ρ₀ R 1 2 (by decide), pd_const, pdS, pdA, if_pos rfl, if_neg (by decide),
      if_neg (by decide), if_pos rfl, hp]; simp only [cA]; ring
  · show pd (fun z => Upol κ lam ρ₀ R z 2 0) 0 x + pd (fun z => Upol κ lam ρ₀ R z 2 1) 1 x
      + pd (fun z => Upol κ lam ρ₀ R z 2 2) 2 x = 0
    rw [Upol_zero κ lam ρ₀ R 2 0 (by decide), Upol_zero κ lam ρ₀ R 2 1 (by decide), Upol_22, pd_const, pd_const, pdA,
      if_neg (by decide), if_neg (by decide)]; ring
  · show pd (fun z => Upol κ lam ρ₀ R z 3 0) 0 x + pd (fun z => Upol κ lam ρ₀ R z 3 1) 1 x
      + pd (fun z => Upol κ lam ρ₀ R z 3 2) 2 x = 0
    rw [Upol_zero κ lam ρ₀ R 3 0 (by decide), Upol_zero κ lam ρ₀ R 3 1 (by decide),
      Upol_zero κ lam ρ₀ R 3 2 (by decide), pd_const, pd_const, pd_const]; ring

theorem pd_U16_pol {κ lam ρ₀ R : ℝ} (hR : 0 < R) (hκ : κ ≠ 0) {x : Pt} (hx : x ∈ boxP) (σ ν c : Fin 4) :
    pd (fun z => U16 κ lam ρ₀ (gPol R) uRest ν σ z) c x = pd (fun z => Upol κ lam ρ₀ R z σ ν) c x :=
  pd_eq_of_eventuallyEq (Filter.eventually_of_mem (isOpen_boxP.mem_nhds hx) fun z hz => U16_pol hR hκ hz σ ν) c

theorem intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (h : ∀ a ∈ Set.Ioo u v, f a = g a) :
    ∫ a in u..v, f a = ∫ a in u..v, g a := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

theorem intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (h : ∀ a ∈ Set.Ioo u v, f a = g a)
    (hg : IntervalIntegrable g volume u v) : IntervalIntegrable f volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv] at hg ⊢
  exact hg.congr_fun (fun a ha => (h a ha).symm) measurableSet_Ioo

theorem Ipol_zero (t : ℝ) : Ipol (fun _ => 0) t = 0 := by
  simp [Ipol]

theorem eq9_457 : Eq9_457 := by
  intro κ lam ρ₀ R hR hκ
  refine ⟨fun x hx σ hσ => ?_, fun x hx σ => ?_, fun x hx => ?_, fun b => ?_, fun b c t b0 b1 => ?_, fun hl => ?_⟩
  · have h0 : Real.sin (x 0) = 0 := by rcases hx with h | h <;> rw [h] <;> simp
    fin_cases σ
    · exact absurd rfl hσ
    all_goals simp [Upol, arr17, arr18, arr20, sgPol, h0]
  · have h1 : Real.sin (x 1) = 0 := by rcases hx with h | h <;> rw [h] <;> simp
    fin_cases σ <;> simp [Upol, arr17, arr18, arr20, sgPol, h1]
  · have h0 : Real.sin (x 0) = 0 := by rcases hx with h | h <;> rw [h] <;> simp
    have hc : Real.cos (x 0) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 0)]
    have e1 : R / κ * arr20 x 0 0 = R * Real.sin (x 1) / κ := by simp [arr20, hc]; ring
    have e2 : Upol κ lam ρ₀ R x 0 0 = R * Real.sin (x 1) / κ := by simp [Upol, arr17, arr18, arr20, sgPol, h0, hc]; ring
    refine ⟨e1, e2, fun b0 b1 => ?_⟩
    rw [e2]
    have := Real.sin_pos_of_pos_of_lt_pi b0 b1
    exact div_ne_zero (mul_ne_zero hR.ne' this.ne') hκ
  · simp
  · -- on the open interval the integrand is ∂/∂ϑ₁ of the closed form
    set p := lam * R ^ 3 / κ
    set q := R / κ
    have hEq : ∀ a ∈ Set.Ioo (0 : ℝ) Real.pi,
        pd (fun z => U16 κ lam ρ₀ (gPol R) uRest 0 0 z) 0 ![a, b, c, t]
          = 2 * (p - q) * Real.sin a * Real.cos a * Real.sin b := by
      intro a ha
      have hx : (![a, b, c, t] : Pt) ∈ boxP := ⟨ha.1, ha.2, b0, b1⟩
      rw [pd_U16_pol hR hκ hx, Upol_00, pdA, if_pos rfl, if_neg (by decide), add_zero]
      rfl
    have hcont : Continuous fun a : ℝ => 2 * (p - q) * Real.sin a * Real.cos a * Real.sin b := by fun_prop
    refine ⟨intervalIntegrable_congr_Ioo Real.pi_pos.le hEq (hcont.intervalIntegrable _ _), ?_⟩
    rw [intervalIntegral_congr_Ioo Real.pi_pos.le hEq]
    have hd : ∀ a ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun s => (p - q) * Real.sin s ^ 2 * Real.sin b)
          (2 * (p - q) * Real.sin a * Real.cos a * Real.sin b) a := by
      intro a _
      have := ((hasDerivAt_sin_sq a).const_mul (p - q)).mul_const (Real.sin b)
      convert this using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    simp
  · have hp : lam * R ^ 3 / κ = R / κ := by
      rw [show lam * R ^ 3 = (lam * R ^ 2) * R by ring, hl, one_mul]
    have hpt : ∀ (x : Pt) (σ : Fin 4), x ∈ boxP →
        pd (fun z => U16 κ lam ρ₀ (gPol R) uRest 0 σ z) 0 x + pd (fun z => U16 κ lam ρ₀ (gPol R) uRest 1 σ z) 1 x
          + pd (fun z => U16 κ lam ρ₀ (gPol R) uRest 2 σ z) 2 x = 0 := by
      intro x σ hx
      rw [pd_U16_pol hR hκ hx, pd_U16_pol hR hκ hx, pd_U16_pol hR hκ hx]
      exact spat_pol hp x σ
    refine ⟨fun x σ a0 a1 b0 b1 => ?_, fun σ t => ?_⟩
    · have hx : x ∈ boxP := ⟨a0, a1, b0, b1⟩
      refine ⟨?_, hpt x σ hx⟩
      have h3 : pd (fun z => U16 κ lam ρ₀ (gPol R) uRest 3 σ z) 3 x = 0 := by
        rw [pd_U16_pol hR hκ hx]; exact d3_pol κ lam ρ₀ R x σ
      rw [Fin.sum_univ_four, h3, hpt x σ hx, add_zero]
    · rw [Ipol_congr (g := fun _ => 0) fun x hx => hpt x σ hx, Ipol_zero]

end PartB

section PartC

open Real
open Einstein1915.Nov18 (xs ee pd_xs pd_xs_mul differentiableAt_xs pd_div_fun pd_pow_fun differentiableAt_div_fun)

/-! ## The chart of the Nachtrag -/

/-- x₁² + x₂² + x₃². -/
noncomputable def qN (x : Pt) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- The diagonal of the Nachtrag's line element. -/
noncomputable def dN (R : ℝ) (x : Pt) : Fin 4 → ℝ := ![-1 / wN R x ^ 2, -1 / wN R x ^ 2, -1 / wN R x ^ 2, 1]

theorem gNach_eq (R : ℝ) : gNach R = fun z => Matrix.diagonal (dN R z) := rfl

theorem wN_pos (R : ℝ) (x : Pt) : 0 < wN R x := by
  unfold wN; positivity

theorem wN_eq (R : ℝ) (x : Pt) : wN R x = 1 + qN x / (4 * R ^ 2) := by
  unfold wN qN; ring

theorem differentiableAt_wN (R : ℝ) (x : Pt) : DifferentiableAt ℝ (fun z => wN R z) x := by
  unfold wN; fun_prop

theorem pd_wN (R : ℝ) (x : Pt) (c : Fin 4) : pd (fun z => wN R z) c x = xs x c / (2 * R ^ 2) := by
  have d0 := differentiableAt_xs x 0
  have d1 := differentiableAt_xs x 1
  have d2 := differentiableAt_xs x 2
  have hq : (fun z => wN R z)
      = fun z => 1 + 1 / (4 * R ^ 2) * (xs z 0 * xs z 0 + xs z 1 * xs z 1 + xs z 2 * xs z 2) := by
    funext z
    simp only [wN, xs, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, if_false]
    ring
  have h00 : DifferentiableAt ℝ (fun z => xs z 0 * xs z 0) x := d0.mul d0
  have h11 : DifferentiableAt ℝ (fun z => xs z 1 * xs z 1) x := d1.mul d1
  have h22 : DifferentiableAt ℝ (fun z => xs z 2 * xs z 2) x := d2.mul d2
  have h01 : DifferentiableAt ℝ (fun z => xs z 0 * xs z 0 + xs z 1 * xs z 1) x := h00.add h11
  have hD : DifferentiableAt ℝ (fun z => xs z 0 * xs z 0 + xs z 1 * xs z 1 + xs z 2 * xs z 2) x := h01.add h22
  have hC : DifferentiableAt ℝ (fun z => 1 / (4 * R ^ 2) * (xs z 0 * xs z 0 + xs z 1 * xs z 1 + xs z 2 * xs z 2)) x :=
    hD.const_mul _
  rw [hq, pd_add (differentiableAt_const (1 : ℝ)) hC, pd_const, pd_const_mul hD, pd_add h01 h22, pd_add h00 h11,
    pd_xs_mul, pd_xs_mul, pd_xs_mul]
  fin_cases c <;> simp [ee, xs] <;> ring

theorem dN_ne (R : ℝ) (x : Pt) (i : Fin 4) : dN R x i ≠ 0 := by
  have := (wN_pos R x).ne'
  fin_cases i <;> simp [dN, this]

/-- ∂(dN i)/∂x_c. -/
noncomputable def pdN (R : ℝ) (x : Pt) (i c : Fin 4) : ℝ := if i = 3 then 0 else xs x c / (R ^ 2 * wN R x ^ 3)

theorem pd_dN (R : ℝ) (hR : R ≠ 0) (x : Pt) (i c : Fin 4) : pd (fun z => dN R z i) c x = pdN R x i c := by
  have hw := (wN_pos R x).ne'
  have hdw := differentiableAt_wN R x
  have hd2 : DifferentiableAt ℝ (fun z => wN R z ^ 2) x := hdw.pow 2
  have key : pd (fun z => -1 / wN R z ^ 2) c x = xs x c / (R ^ 2 * wN R x ^ 3) := by
    rw [pd_div_fun (differentiableAt_const (-1 : ℝ)) hd2 (pow_ne_zero 2 hw), pd_const, pd_pow_fun hdw, pd_wN]
    field_simp; ring
  fin_cases i
  · exact key
  · exact key
  · exact key
  · change pd (fun _ => (1 : ℝ)) c x = _
    rw [pd_const]; simp [pdN]

theorem chr23_nach {R : ℝ} (hR : R ≠ 0) (x : Pt) (μ ν τ : Fin 4) :
    chr23 (gNach R) μ ν τ x = (dN R x τ)⁻¹ * (1 / 2 * ((if μ = τ then pdN R x μ ν else 0)
      + (if ν = τ then pdN R x ν μ else 0) - (if μ = ν then pdN R x μ τ else 0))) := by
  rw [gNach_eq, chr23_diag _ (dN_ne R x), br_diag]
  simp only [pd_dN R hR]

theorem gup_nach (R : ℝ) (x : Pt) (μ ν : Fin 4) : gup (gNach R x) μ ν = if μ = ν then (dN R x μ)⁻¹ else 0 :=
  gup_diag (dN_ne R x) μ ν

theorem sqrtg_nach (R : ℝ) (x : Pt) : sqrtg (gNach R) x = 1 / wN R x ^ 3 := by
  have hw := wN_pos R x
  rw [gNach_eq, sqrtg_diag]
  have e : -(dN R x 0 * dN R x 1 * dN R x 2 * dN R x 3) = (1 / wN R x ^ 3) ^ 2 := by
    simp [dN]; field_simp
  rw [e, Real.sqrt_sq (by positivity)]

theorem Pbr_nach {R : ℝ} (hR : R ≠ 0) (x : Pt) : Pbr (gNach R) x = -qN x / (2 * R ^ 4) := by
  have hw := (wN_pos R x).ne'
  simp only [Pbr, gup_nach, chr23_nach hR]
  simp [Fin.sum_univ_four, pdN, dN, xs, qN]
  field_simp
  ring

/-- 𝔤^{μν} of the Nachtrag's line element. -/
noncomputable def gfN (R : ℝ) (z : Pt) (μ ν : Fin 4) : ℝ :=
  if μ = ν then (if μ = 3 then 1 / wN R z ^ 3 else -1 / wN R z) else 0

theorem gf_nach (R : ℝ) (z : Pt) (μ ν : Fin 4) : gf (gNach R) z μ ν = gfN R z μ ν := by
  have hw := (wN_pos R z).ne'
  simp only [gf, sqrtg_nach, gup_nach, gfN]
  fin_cases μ <;> fin_cases ν <;> simp [dN] <;> field_simp

theorem gfd_nach {R : ℝ} (hR : R ≠ 0) (x : Pt) (σ μ ν : Fin 4) :
    gfd (gNach R) σ x μ ν
      = if μ = ν then (if μ = 3 then -3 * xs x σ / (2 * R ^ 2 * wN R x ^ 4) else xs x σ / (2 * R ^ 2 * wN R x ^ 2))
        else 0 := by
  have hw := (wN_pos R x).ne'
  have hdw := differentiableAt_wN R x
  have e : (fun z => gf (gNach R) z μ ν) = fun z => gfN R z μ ν := funext fun z => gf_nach R z μ ν
  rw [gfd, e]
  by_cases hμν : μ = ν
  · subst hμν
    by_cases h3 : μ = 3
    · subst h3
      simp only [gfN, if_true]
      have hd3 : DifferentiableAt ℝ (fun z => wN R z ^ 3) x := hdw.pow 3
      rw [pd_div_fun (differentiableAt_const (1 : ℝ)) hd3 (pow_ne_zero 3 hw), pd_const, pd_pow_fun hdw, pd_wN]
      field_simp; ring
    · simp only [gfN, if_true, h3, if_false]
      rw [pd_div_fun (differentiableAt_const (-1 : ℝ)) hdw hw, pd_const, pd_wN]
      field_simp; ring
  · simp only [gfN, hμν, if_false, pd_const]

theorem t2_nach {κ R : ℝ} (hR : R ≠ 0) (hκ : κ ≠ 0) (x : Pt) (ν σ : Fin 4) :
    t2 κ (gNach R) ν σ x = (2 * xs x ν * xs x σ - qN x * dl ν σ) / (4 * κ * R ^ 4 * wN R x ^ 3) := by
  have hw := (wN_pos R x).ne'
  simp only [t2, GstarP, dG19a, sqrtg_nach, Pbr_nach hR, chr23_nach hR, gfd_nach hR]
  fin_cases ν <;> fin_cases σ <;> simp [Fin.sum_univ_four, dl, pdN, dN, xs, qN] <;> field_simp <;> ring

theorem Tfr_nach (R ρ₀ : ℝ) (x : Pt) (ν σ : Fin 4) :
    Tfr (gNach R) uRest ρ₀ ν σ x = ρ₀ * dl σ 3 * dl ν 3 / wN R x ^ 3 := by
  simp only [Tfr, sqrtg_nach]
  fin_cases ν <;> fin_cases σ <;> simp [gNach, dN, uRest, Fin.sum_univ_four, Matrix.diagonal_apply, dl] <;> ring

theorem t1_nach (κ lam R : ℝ) (x : Pt) (ν σ : Fin 4) : t1 κ lam (gNach R) ν σ x = lam / κ * dl ν σ / wN R x ^ 3 := by
  simp only [t1, GstarL, sqrtg_nach]; ring

/-- The numerator of 𝔘^ν_σ in the Nachtrag's chart, 𝔘^ν_σ = NN/w³. -/
noncomputable def NN (κ lam ρ₀ R : ℝ) (ν σ : Fin 4) (z : Pt) : ℝ :=
  (ρ₀ * dl σ 3 * dl ν 3 + lam / κ * dl ν σ) + 1 / (4 * κ * R ^ 4) * (2 * (xs z ν * xs z σ) - dl ν σ * qN z)

theorem U16_nach {κ lam ρ₀ R : ℝ} (hR : R ≠ 0) (hκ : κ ≠ 0) (z : Pt) (ν σ : Fin 4) :
    U16 κ lam ρ₀ (gNach R) uRest ν σ z = NN κ lam ρ₀ R ν σ z / wN R z ^ 3 := by
  have hw := (wN_pos R z).ne'
  rw [U16, Tfr_nach, t1_nach, t2_nach hR hκ, NN]
  field_simp

theorem pd_qN (x : Pt) (c : Fin 4) : pd qN c x = 2 * xs x c := by
  have d0 := differentiableAt_xs x 0
  have d1 := differentiableAt_xs x 1
  have d2 := differentiableAt_xs x 2
  have hq : qN = fun z => xs z 0 * xs z 0 + xs z 1 * xs z 1 + xs z 2 * xs z 2 := by
    funext z
    simp only [qN, xs, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, if_false]
    ring
  have h00 : DifferentiableAt ℝ (fun z => xs z 0 * xs z 0) x := d0.mul d0
  have h11 : DifferentiableAt ℝ (fun z => xs z 1 * xs z 1) x := d1.mul d1
  have h22 : DifferentiableAt ℝ (fun z => xs z 2 * xs z 2) x := d2.mul d2
  have h01 : DifferentiableAt ℝ (fun z => xs z 0 * xs z 0 + xs z 1 * xs z 1) x := h00.add h11
  rw [hq, pd_add h01 h22, pd_add h00 h11, pd_xs_mul, pd_xs_mul, pd_xs_mul]
  fin_cases c <;> simp [ee, xs] <;> ring

theorem differentiableAt_qN (x : Pt) : DifferentiableAt ℝ qN x := by
  unfold qN; fun_prop

theorem differentiableAt_NN (κ lam ρ₀ R : ℝ) (x : Pt) (ν σ : Fin 4) : DifferentiableAt ℝ (NN κ lam ρ₀ R ν σ) x := by
  have hm : DifferentiableAt ℝ (fun z => xs z ν * xs z σ) x := (differentiableAt_xs x ν).mul (differentiableAt_xs x σ)
  have hq : DifferentiableAt ℝ (fun z => dl ν σ * qN z) x := (differentiableAt_qN x).const_mul _
  have h2 : DifferentiableAt ℝ (fun z => 2 * (xs z ν * xs z σ)) x := hm.const_mul _
  exact (differentiableAt_const _).add ((h2.sub hq).const_mul _)

theorem pd_NN (κ lam ρ₀ R : ℝ) (x : Pt) (ν σ c : Fin 4) :
    pd (NN κ lam ρ₀ R ν σ) c x
      = 1 / (4 * κ * R ^ 4) * (2 * (ee ν c * xs x σ + xs x ν * ee σ c) - dl ν σ * (2 * xs x c)) := by
  have hm : DifferentiableAt ℝ (fun z => xs z ν * xs z σ) x := (differentiableAt_xs x ν).mul (differentiableAt_xs x σ)
  have hq : DifferentiableAt ℝ (fun z => dl ν σ * qN z) x := (differentiableAt_qN x).const_mul _
  have h2 : DifferentiableAt ℝ (fun z => 2 * (xs z ν * xs z σ)) x := hm.const_mul _
  have hs : DifferentiableAt ℝ (fun z => 2 * (xs z ν * xs z σ) - dl ν σ * qN z) x := h2.sub hq
  have e : NN κ lam ρ₀ R ν σ = fun z => (ρ₀ * dl σ 3 * dl ν 3 + lam / κ * dl ν σ)
      + 1 / (4 * κ * R ^ 4) * (2 * (xs z ν * xs z σ) - dl ν σ * qN z) := rfl
  rw [e, pd_add (differentiableAt_const _) (hs.const_mul _), pd_const, pd_const_mul hs, pd_sub h2 hq,
    pd_const_mul hm, pd_const_mul (differentiableAt_qN x), pd_xs_mul, pd_qN, zero_add]

theorem pd_U16_nach {κ lam ρ₀ R : ℝ} (hR : R ≠ 0) (hκ : κ ≠ 0) (x : Pt) (ν σ c : Fin 4) :
    pd (fun z => U16 κ lam ρ₀ (gNach R) uRest ν σ z) c x
      = (pd (NN κ lam ρ₀ R ν σ) c x * wN R x ^ 3 - NN κ lam ρ₀ R ν σ x * (3 * wN R x ^ 2 * (xs x c / (2 * R ^ 2))))
        / (wN R x ^ 3) ^ 2 := by
  have hw := (wN_pos R x).ne'
  have hdw := differentiableAt_wN R x
  have hd3 : DifferentiableAt ℝ (fun z => wN R z ^ 3) x := hdw.pow 3
  have e : (fun z => U16 κ lam ρ₀ (gNach R) uRest ν σ z) = fun z => NN κ lam ρ₀ R ν σ z / wN R z ^ 3 :=
    funext fun z => U16_nach hR hκ z ν σ
  rw [e, pd_div_fun (differentiableAt_NN κ lam ρ₀ R x ν σ) hd3 (pow_ne_zero 3 hw), pd_pow_fun hdw, pd_wN]
  push_cast; ring

theorem cons_nach {κ lam ρ₀ R : ℝ} (hR : R ≠ 0) (hκ : κ ≠ 0) (hl : lam * R ^ 2 = 1) (x : Pt) (σ : Fin 4) :
    ∑ ν, pd (fun z => U16 κ lam ρ₀ (gNach R) uRest ν σ z) ν x = 0 := by
  have hw := (wN_pos R x).ne'
  have hlam : lam = 1 / R ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hR) hl
  simp only [Fin.sum_univ_four, pd_U16_nach hR hκ, pd_NN]
  have hwq : wN R x = 1 + qN x / (4 * R ^ 2) := wN_eq R x
  fin_cases σ <;> simp [NN, ee, xs, dl, qN] <;> rw [hwq] <;> simp only [qN, hlam] <;> field_simp <;> ring

theorem div3_nach {κ lam ρ₀ R : ℝ} (hR : R ≠ 0) (hκ : κ ≠ 0) (x : Pt) (σ : Fin 4) :
    pd (fun z => U16 κ lam ρ₀ (gNach R) uRest 3 σ z) 3 x = 0 := by
  rw [pd_U16_nach hR hκ, pd_NN]
  fin_cases σ <;> simp [NN, ee, xs, dl]

theorem eqFlux459 : EqFlux459 := by
  intro κ lam ρ₀ R hR hκ hl
  have hsp : ∀ (x : Pt) (σ : Fin 4),
      pd (fun z => U16 κ lam ρ₀ (gNach R) uRest 0 σ z) 0 x + pd (fun z => U16 κ lam ρ₀ (gNach R) uRest 1 σ z) 1 x
        + pd (fun z => U16 κ lam ρ₀ (gNach R) uRest 2 σ z) 2 x = 0 := by
    intro x σ
    have h := cons_nach (ρ₀ := ρ₀) hR.ne' hκ hl x σ
    rw [Fin.sum_univ_four, div3_nach hR.ne' hκ, add_zero] at h
    exact h
  refine ⟨fun x σ => cons_nach (ρ₀ := ρ₀) hR.ne' hκ hl x σ, hsp, fun σ r t _ => ?_⟩
  simp only [JN, hsp, integral_zero]

/-! ## The substitutions of p. 459 -/

theorem U16_nach_3i {κ lam ρ₀ R : ℝ} (hR : R ≠ 0) (hκ : κ ≠ 0) (x : Pt) (i : Fin 4) (hi : i ≠ 3) :
    U16 κ lam ρ₀ (gNach R) uRest 3 i x = 0 := by
  rw [U16_nach hR hκ]
  fin_cases i <;> simp_all [NN, xs, dl]

theorem U16_nach_i3 {κ lam ρ₀ R : ℝ} (hR : R ≠ 0) (hκ : κ ≠ 0) (x : Pt) (i : Fin 4) (hi : i ≠ 3) :
    U16 κ lam ρ₀ (gNach R) uRest i 3 x = 0 := by
  rw [U16_nach hR hκ]
  fin_cases i <;> simp_all [NN, xs, dl]

theorem wN_rotA (R t : ℝ) (x : Pt) : wN R (ext4 (rotA t) *ᵥ x) = wN R x := by
  have h := Real.sin_sq_add_cos_sq (t * Real.pi)
  have h0 : (ext4 (rotA t) *ᵥ x) 0 = Real.cos (t * Real.pi) * x 0 - Real.sin (t * Real.pi) * x 1 := by
    simp [ext4, rotA, mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h1 : (ext4 (rotA t) *ᵥ x) 1 = Real.sin (t * Real.pi) * x 0 + Real.cos (t * Real.pi) * x 1 := by
    simp [ext4, rotA, mulVec, dotProduct, Fin.sum_univ_four]
  have h2 : (ext4 (rotA t) *ᵥ x) 2 = x 2 := by
    simp [ext4, rotA, mulVec, dotProduct, Fin.sum_univ_four]
  unfold wN; rw [h0, h1, h2]
  linear_combination (1 / (4 * R ^ 2) * (x 0 ^ 2 + x 1 ^ 2)) * h

theorem wN_rotB (R t : ℝ) (x : Pt) : wN R (ext4 (rotB t) *ᵥ x) = wN R x := by
  have h := Real.sin_sq_add_cos_sq (t * Real.pi)
  have h0 : (ext4 (rotB t) *ᵥ x) 0 = x 0 := by
    simp [ext4, rotB, mulVec, dotProduct, Fin.sum_univ_four]
  have h1 : (ext4 (rotB t) *ᵥ x) 1 = Real.cos (t * Real.pi) * x 1 - Real.sin (t * Real.pi) * x 2 := by
    simp [ext4, rotB, mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h2 : (ext4 (rotB t) *ᵥ x) 2 = Real.sin (t * Real.pi) * x 1 + Real.cos (t * Real.pi) * x 2 := by
    simp [ext4, rotB, mulVec, dotProduct, Fin.sum_univ_four]
  unfold wN; rw [h0, h1, h2]
  linear_combination (1 / (4 * R ^ 2) * (x 1 ^ 2 + x 2 ^ 2)) * h

theorem eqSub459 : EqSub459 := by
  have hcs := fun t : ℝ => Real.sin_sq_add_cos_sq (t * Real.pi)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun t => ⟨?_, ?_⟩, fun R t x => ?_, fun R t x => ?_, fun κ lam ρ₀ R x i hR hi => ?_,
    fun κ lam ρ₀ R t i hR hi => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rotA, subA]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rotB, subB]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rotA, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rotB, Matrix.one_apply]
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [rotA] <;> fun_prop
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [rotB] <;> fun_prop
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rotA, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      first | ring1 | linear_combination hcs t
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rotB, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      first | ring1 | linear_combination hcs t
  · rw [show gNach R (ext4 (rotA t) *ᵥ x) = Matrix.diagonal (dN R x) by
      rw [gNach_eq]; simp only [dN, wN_rotA]]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ext4, rotA, dN, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply, gNach] <;>
      first | ring1 | linear_combination (-1 / wN R x ^ 2) * hcs t
  · rw [show gNach R (ext4 (rotB t) *ᵥ x) = Matrix.diagonal (dN R x) by
      rw [gNach_eq]; simp only [dN, wN_rotB]]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ext4, rotB, dN, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply, gNach] <;>
      first | ring1 | linear_combination (-1 / wN R x ^ 2) * hcs t
  · by_cases hκ : κ = 0
    · subst hκ
      simp only [U16, Tfr_nach, t1, GstarL, t2, GstarP, dG19a]
      fin_cases i <;> simp_all [dl]
    · exact U16_nach_3i hR.ne' hκ x i hi
  · have h0 : ∀ ξ, U16 κ lam ρ₀ (gNach R) uRest 3 i (pt3 ξ t) = 0 := by
      intro ξ
      by_cases hκ : κ = 0
      · subst hκ
        simp only [U16, Tfr_nach, t1, GstarL, t2, GstarP, dG19a]
        fin_cases i <;> simp_all [dl]
      · exact U16_nach_3i hR.ne' hκ _ i hi
    simp only [JN, h0, integral_zero]

/-! ## Integrals over ℝ³ in the chart of the Nachtrag -/

noncomputable def qξ (ξ : Fin 3 → ℝ) : ℝ := ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2

noncomputable def wq (R q : ℝ) : ℝ := 1 + 1 / (4 * R ^ 2) * q

theorem qN_pt3 (ξ : Fin 3 → ℝ) (t : ℝ) : qN (pt3 ξ t) = qξ ξ := by simp [qN, pt3, qξ]

theorem wN_pt3 (R : ℝ) (ξ : Fin 3 → ℝ) (t : ℝ) : wN R (pt3 ξ t) = wq R (qξ ξ) := by simp [wN, pt3, wq, qξ]

theorem wq_pos (R : ℝ) {q : ℝ} (hq : 0 ≤ q) : 0 < wq R q := by unfold wq; positivity

theorem normsq_E (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = qξ x.ofLp := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [qξ, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

theorem ball_vol_E : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

theorem JN_univ_radial (G : ℝ → ℝ) (f : Pt → ℝ) (t : ℝ) (hf : ∀ ξ, f (pt3 ξ t) = G (qξ ξ)) :
    JN Set.univ f t = 4 * Real.pi * ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * G (y ^ 2) := by
  have h2 : ∫ ξ, f (pt3 ξ t) = ∫ x : EuclideanSpace ℝ (Fin 3), (fun y => G (y ^ 2)) ‖x‖ := by
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
      (fun ξ => f (pt3 ξ t))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show f (pt3 x.ofLp t) = G (‖x‖ ^ 2)
    rw [hf, normsq_E]
  have h3 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun y => G (y ^ 2))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  unfold JN
  rw [Measure.restrict_univ, h2, h3, hfin, ball_vol_E]
  simp only [nsmul_eq_mul, smul_eq_mul, show (3 : ℕ) - 1 = 2 from rfl]
  push_cast
  ring

theorem integrable_radial (G : ℝ → ℝ) (f : Pt → ℝ) (t : ℝ) (hf : ∀ ξ, f (pt3 ξ t) = G (qξ ξ)) :
    Integrable (fun ξ => f (pt3 ξ t)) ↔ IntegrableOn (fun y => y ^ 2 * G (y ^ 2)) (Set.Ioi 0) := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  have e : ((fun ξ => f (pt3 ξ t)) ∘ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
      = fun x : EuclideanSpace ℝ (Fin 3) => (fun y => G (y ^ 2)) ‖x‖ := by
    funext x
    show f (pt3 x.ofLp t) = G (‖x‖ ^ 2)
    rw [hf, normsq_E]
  rw [e]
  have h := integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) (f := fun y => G (y ^ 2))
  rw [finrank_euclideanSpace_fin] at h
  simpa only [smul_eq_mul, show (3 : ℕ) - 1 = 2 from rfl] using h

theorem measurableSet_ball3 (r : ℝ) : MeasurableSet (ball3 r) :=
  measurableSet_lt (by fun_prop) measurable_const

theorem JN_ball_radial (G : ℝ → ℝ) (f : Pt → ℝ) (t : ℝ) (hf : ∀ ξ, f (pt3 ξ t) = G (qξ ξ)) {r : ℝ} (hr : 0 < r) :
    JN (ball3 r) f t = 4 * Real.pi * ∫ y in (0 : ℝ)..r, y ^ 2 * G (y ^ 2) := by
  have h2 : ∫ ξ, (ball3 r).indicator (fun ξ => f (pt3 ξ t)) ξ
      = ∫ x : EuclideanSpace ℝ (Fin 3), (Set.Iio r).indicator (fun y => G (y ^ 2)) ‖x‖ := by
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
      ((ball3 r).indicator (fun ξ => f (pt3 ξ t)))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (ball3 r).indicator (fun ξ => f (pt3 ξ t)) x.ofLp = (Set.Iio r).indicator (fun y => G (y ^ 2)) ‖x‖
    have hn := normsq_E x
    have hx0 := norm_nonneg x
    by_cases hx : ‖x‖ < r
    · have h3 : x.ofLp ∈ ball3 r := by
        show qξ x.ofLp < r ^ 2
        rw [← hn]; nlinarith
      rw [Set.indicator_of_mem h3, Set.indicator_of_mem (show ‖x‖ ∈ Set.Iio r from hx)]
      simp only [hf, hn]
    · have h3 : x.ofLp ∉ ball3 r := by
        show ¬ qξ x.ofLp < r ^ 2
        rw [← hn, not_lt] at *; nlinarith
      rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem (show ‖x‖ ∉ Set.Iio r from hx)]
  have h3 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    ((Set.Iio r).indicator (fun y => G (y ^ 2)))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have h4 : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (Set.Iio r).indicator (fun y => G (y ^ 2)) y
      = ∫ y in (0 : ℝ)..r, y ^ 2 * G (y ^ 2) := by
    have : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (Set.Iio r).indicator (fun y => G (y ^ 2)) y
        = ∫ y in Set.Ioi (0 : ℝ), (Set.Iio r).indicator (fun y => y ^ 2 * G (y ^ 2)) y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      by_cases hy : y < r
      · simp [Set.indicator_of_mem (show y ∈ Set.Iio r from hy)]
      · simp [Set.indicator_of_notMem (show y ∉ Set.Iio r from hy)]
    rw [this, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, intervalIntegral.integral_of_le hr.le,
      integral_Ioc_eq_integral_Ioo]
  unfold JN
  rw [← integral_indicator (measurableSet_ball3 r), h2, h3, hfin, ball_vol_E, h4]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-! ### The two radial integrals -/

theorem tendsto_rat0 {P : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hP : ∀ u, 0 < u → |P u| ≤ c * (u * (1 + u ^ 2))) :
    Tendsto (fun u => P u / (1 + u ^ 2) ^ 2) atTop (𝓝 0) := by
  have hc : Tendsto (fun u : ℝ => c / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + u ^ 2) ^ 2),
    div_le_div_iff₀ (by positivity) hu]
  have h1 : |P u| * u ≤ c * (u * (1 + u ^ 2)) * u := mul_le_mul_of_nonneg_right (hP u hu) hu.le
  have h2 : c * (u * (1 + u ^ 2)) * u ≤ c * (1 + u ^ 2) ^ 2 := by
    have : c * (u * (1 + u ^ 2)) * u = c * (1 + u ^ 2) ^ 2 - c * (1 + u ^ 2) := by ring
    rw [this]; nlinarith [mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ 1 + u ^ 2)]
  linarith

/-- An antiderivative of y² / w³, w = 1 + y²/4R². -/
noncomputable def A1 (R y : ℝ) : ℝ :=
  R ^ 3 * (Real.arctan (y / (2 * R)) + (y / (2 * R)) * ((y / (2 * R)) ^ 2 - 1) / (1 + (y / (2 * R)) ^ 2) ^ 2)

/-- An antiderivative of y⁴ / w³. -/
noncomputable def A2 (R y : ℝ) : ℝ :=
  4 * R ^ 5 * (3 * Real.arctan (y / (2 * R)) - (y / (2 * R)) * (5 * (y / (2 * R)) ^ 2 + 3) / (1 + (y / (2 * R)) ^ 2) ^ 2)

theorem hasDerivAt_A1 {R : ℝ} (hR : 0 < R) (y : ℝ) : HasDerivAt (A1 R) (y ^ 2 / wq R (y ^ 2) ^ 3) y := by
  have h2R : (2 * R) ≠ 0 := by positivity
  have hu : HasDerivAt (fun y => y / (2 * R)) (1 / (2 * R)) y := (hasDerivAt_id y).div_const (2 * R)
  set u := y / (2 * R) with hu_def
  have hD : (1 + u ^ 2) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun y => (y / (2 * R)) * ((y / (2 * R)) ^ 2 - 1))
      (1 / (2 * R) * (u ^ 2 - 1) + u * (2 * u * (1 / (2 * R)))) y := by
    have := hu.mul ((hu.pow 2).sub_const 1)
    convert this using 1; simp [hu_def]
  have hden : HasDerivAt (fun y => (1 + (y / (2 * R)) ^ 2) ^ 2) (2 * (1 + u ^ 2) * (2 * u * (1 / (2 * R)))) y := by
    have := ((hu.pow 2).const_add 1).pow 2
    convert this using 1; simp [hu_def]
  have h := (hu.arctan.add (hnum.div hden hD)).const_mul (R ^ 3)
  unfold A1
  convert h using 1
  have hw : wq R (y ^ 2) = 1 + u ^ 2 := by simp [wq, hu_def]; field_simp; ring
  rw [hw]
  have hy : y = 2 * R * u := by simp [hu_def]; field_simp
  rw [hy]
  field_simp
  ring

theorem hasDerivAt_A2 {R : ℝ} (hR : 0 < R) (y : ℝ) : HasDerivAt (A2 R) (y ^ 4 / wq R (y ^ 2) ^ 3) y := by
  have h2R : (2 * R) ≠ 0 := by positivity
  have hu : HasDerivAt (fun y => y / (2 * R)) (1 / (2 * R)) y := (hasDerivAt_id y).div_const (2 * R)
  set u := y / (2 * R) with hu_def
  have hD : (1 + u ^ 2) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun y => (y / (2 * R)) * (5 * (y / (2 * R)) ^ 2 + 3))
      (1 / (2 * R) * (5 * u ^ 2 + 3) + u * (5 * (2 * u * (1 / (2 * R))))) y := by
    have := hu.mul (((hu.pow 2).const_mul 5).add_const 3)
    convert this using 1; simp [hu_def]
  have hden : HasDerivAt (fun y => (1 + (y / (2 * R)) ^ 2) ^ 2) (2 * (1 + u ^ 2) * (2 * u * (1 / (2 * R)))) y := by
    have := ((hu.pow 2).const_add 1).pow 2
    convert this using 1; simp [hu_def]
  have h := ((hu.arctan.const_mul 3).sub (hnum.div hden hD)).const_mul (4 * R ^ 5)
  unfold A2
  convert h using 1
  have hw : wq R (y ^ 2) = 1 + u ^ 2 := by simp [wq, hu_def]; field_simp; ring
  rw [hw]
  have hy : y = 2 * R * u := by simp [hu_def]; field_simp
  rw [hy]
  field_simp
  ring

theorem tendsto_u {R : ℝ} (hR : 0 < R) : Tendsto (fun y : ℝ => y / (2 * R)) atTop atTop :=
  tendsto_id.atTop_div_const (by positivity)

theorem tendsto_arctan_u {R : ℝ} (hR : 0 < R) :
    Tendsto (fun y : ℝ => Real.arctan (y / (2 * R))) atTop (𝓝 (Real.pi / 2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_u hR)

theorem tendsto_A1 {R : ℝ} (hR : 0 < R) : Tendsto (A1 R) atTop (𝓝 (Real.pi * R ^ 3 / 2)) := by
  have hr : Tendsto (fun u : ℝ => u * (u ^ 2 - 1) / (1 + u ^ 2) ^ 2) atTop (𝓝 0) :=
    tendsto_rat0 (c := 1) zero_le_one fun u hu => by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, mul_pos hu (sq_pos_of_pos hu)]
  have h := ((tendsto_arctan_u hR).add (hr.comp (tendsto_u hR))).const_mul (R ^ 3)
  convert h using 2
  · rfl
  · ring

theorem tendsto_A2 {R : ℝ} (hR : 0 < R) : Tendsto (A2 R) atTop (𝓝 (6 * Real.pi * R ^ 5)) := by
  have hr : Tendsto (fun u : ℝ => u * (5 * u ^ 2 + 3) / (1 + u ^ 2) ^ 2) atTop (𝓝 0) :=
    tendsto_rat0 (c := 5) (by norm_num) fun u hu => by
      rw [abs_of_pos (by positivity)]; nlinarith [sq_nonneg u, mul_pos hu (sq_pos_of_pos hu)]
  have h := (((tendsto_arctan_u hR).const_mul 3).sub (hr.comp (tendsto_u hR))).const_mul (4 * R ^ 5)
  convert h using 2
  · rfl
  · ring

theorem radial_K1 {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y => y ^ 2 / wq R (y ^ 2) ^ 3) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / wq R (y ^ 2) ^ 3 = Real.pi * R ^ 3 / 2 := by
  have hc : ContinuousWithinAt (A1 R) (Set.Ici 0) 0 := (hasDerivAt_A1 hR 0).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (A1 R) (x ^ 2 / wq R (x ^ 2) ^ 3) x := fun x _ => hasDerivAt_A1 hR x
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x ^ 2 / wq R (x ^ 2) ^ 3 := fun x _ =>
    div_nonneg (sq_nonneg x) (pow_nonneg (wq_pos R (sq_nonneg x)).le 3)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd hpos (tendsto_A1 hR)
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi (tendsto_A1 hR)]
  simp [A1]

theorem radial_K2 {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y => y ^ 4 / wq R (y ^ 2) ^ 3) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), y ^ 4 / wq R (y ^ 2) ^ 3 = 6 * Real.pi * R ^ 5 := by
  have hc : ContinuousWithinAt (A2 R) (Set.Ici 0) 0 := (hasDerivAt_A2 hR 0).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (A2 R) (x ^ 4 / wq R (x ^ 2) ^ 3) x := fun x _ => hasDerivAt_A2 hR x
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x ^ 4 / wq R (x ^ 2) ^ 3 := fun x _ =>
    div_nonneg (by positivity) (pow_nonneg (wq_pos R (sq_nonneg x)).le 3)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd hpos (tendsto_A2 hR)
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi (tendsto_A2 hR)]
  simp [A2]

/-- Every part of 𝔘⁴₄ in the Nachtrag's chart is (a + b q)/w³: integrable over ℝ³, with integral 2π²R³a + 24π²R⁵b. -/
theorem radial_ab {R : ℝ} (hR : 0 < R) (f : Pt → ℝ) (t a b : ℝ)
    (hf : ∀ ξ, f (pt3 ξ t) = (a + b * qξ ξ) / wq R (qξ ξ) ^ 3) :
    Integrable (fun ξ => f (pt3 ξ t)) ∧
      JN Set.univ f t = 2 * Real.pi ^ 2 * R ^ 3 * a + 24 * Real.pi ^ 2 * R ^ 5 * b := by
  obtain ⟨i1, v1⟩ := radial_K1 hR
  obtain ⟨i2, v2⟩ := radial_K2 hR
  have e : (fun y : ℝ => y ^ 2 * ((fun q => (a + b * q) / wq R q ^ 3) (y ^ 2)))
      = fun y => a * (y ^ 2 / wq R (y ^ 2) ^ 3) + b * (y ^ 4 / wq R (y ^ 2) ^ 3) := by
    funext y; ring
  have hint : IntegrableOn (fun y : ℝ => y ^ 2 * ((fun q => (a + b * q) / wq R q ^ 3) (y ^ 2))) (Set.Ioi 0) := by
    rw [e]; exact (i1.const_mul a).add (i2.const_mul b)
  refine ⟨(integrable_radial (fun q => (a + b * q) / wq R q ^ 3) f t hf).2 hint, ?_⟩
  rw [JN_univ_radial (fun q => (a + b * q) / wq R q ^ 3) f t hf]
  have e2 : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * ((fun q => (a + b * q) / wq R q ^ 3) (y ^ 2))
      = a * (Real.pi * R ^ 3 / 2) + b * (6 * Real.pi * R ^ 5) := by
    simp only at e
    rw [show (fun y : ℝ => y ^ 2 * ((a + b * y ^ 2) / wq R (y ^ 2) ^ 3))
        = fun y => a * (y ^ 2 / wq R (y ^ 2) ^ 3) + b * (y ^ 4 / wq R (y ^ 2) ^ 3) from e,
      integral_add (i1.const_mul a) (i2.const_mul b), integral_const_mul, integral_const_mul, v1, v2]
  simp only at e2
  rw [e2]; ring

/-! ### 𝔘⁴₄ in the Nachtrag's chart: the energy of the world, the ball, the last sentence -/

theorem qξ_nonneg (ξ : Fin 3 → ℝ) : 0 ≤ qξ ξ := by unfold qξ; positivity

theorem xs_pt3_3 (ξ : Fin 3 → ℝ) (t : ℝ) : xs (pt3 ξ t) 3 = 0 := by simp [xs]

theorem t19_eq' (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ν σ : Fin 4) (y : Pt) :
    t19 κ lam g ν σ y = t1 κ lam g ν σ y + t2 κ g ν σ y := by
  simp only [t19, t1, t2, Gstar]; ring

theorem Tfr33_pt3 (R ρ₀ : ℝ) (ξ : Fin 3 → ℝ) (t : ℝ) :
    Tfr (gNach R) uRest ρ₀ 3 3 (pt3 ξ t) = (ρ₀ + 0 * qξ ξ) / wq R (qξ ξ) ^ 3 := by
  rw [Tfr_nach, wN_pt3]; simp [dl]

theorem t1_33_pt3 (κ lam R : ℝ) (ξ : Fin 3 → ℝ) (t : ℝ) :
    t1 κ lam (gNach R) 3 3 (pt3 ξ t) = (lam / κ + 0 * qξ ξ) / wq R (qξ ξ) ^ 3 := by
  rw [t1_nach, wN_pt3]; simp [dl]

theorem t2_33_pt3 {κ R : ℝ} (hR : R ≠ 0) (hκ : κ ≠ 0) (ξ : Fin 3 → ℝ) (t : ℝ) :
    t2 κ (gNach R) 3 3 (pt3 ξ t) = (0 + (-1 / (4 * κ * R ^ 4)) * qξ ξ) / wq R (qξ ξ) ^ 3 := by
  have hw := (wq_pos R (qξ_nonneg ξ)).ne'
  rw [t2_nach hR hκ, wN_pt3, qN_pt3, xs_pt3_3]
  simp only [dl, if_true]
  field_simp
  try ring

theorem U16_33_pt3 {κ lam ρ₀ R : ℝ} (hR : R ≠ 0) (hκ : κ ≠ 0) (ξ : Fin 3 → ℝ) (t : ℝ) :
    U16 κ lam ρ₀ (gNach R) uRest 3 3 (pt3 ξ t)
      = ((ρ₀ + lam / κ) + (-1 / (4 * κ * R ^ 4)) * qξ ξ) / wq R (qξ ξ) ^ 3 := by
  rw [U16_nach hR hκ, wN_pt3]
  arith_congr
  simp only [NN, dl, if_true, xs_pt3_3, qN_pt3]
  ring

theorem eqNachE459 : EqNachE459 := by
  intro κ lam ρ₀ R t hR hκ hl hρ
  have hR' := hR.ne'
  have hκ' := hκ.ne'
  have hρ₀ : ρ₀ = 2 / (R ^ 2 * κ) := by
    rw [show (2 : ℝ) / (R ^ 2 * κ) = 2 * (1 / (R ^ 2 * κ)) by ring, ← hρ]; ring
  have hlam : lam / κ = 1 / (R ^ 2 * κ) := by rw [hl, hρ]
  obtain ⟨i1, v1⟩ := radial_ab hR (Tfr (gNach R) uRest ρ₀ 3 3) t ρ₀ 0 (Tfr33_pt3 R ρ₀ · t)
  obtain ⟨i2, v2⟩ := radial_ab hR (t1 κ lam (gNach R) 3 3) t (lam / κ) 0 (t1_33_pt3 κ lam R · t)
  obtain ⟨i3, v3⟩ := radial_ab hR (t2 κ (gNach R) 3 3) t 0 (-1 / (4 * κ * R ^ 4)) (t2_33_pt3 hR' hκ' · t)
  obtain ⟨i4, v4⟩ := radial_ab hR (U16 κ lam ρ₀ (gNach R) uRest 3 3) t (ρ₀ + lam / κ) (-1 / (4 * κ * R ^ 4))
    (U16_33_pt3 hR' hκ' · t)
  refine ⟨i1, ?_, i2, ?_, i3, ?_, i4, ?_⟩
  · rw [v1]; ring
  · rw [v2, hl]; ring
  · rw [v3, hρ₀]; field_simp; try ring
  · rw [v4, hlam, hρ₀]; field_simp; try ring

theorem nachLast459 : NachLast459 := by
  intro κ lam ρ₀ R t hR hκ hl hρ
  obtain ⟨-, -, i2, v2, i3, v3, i4, v4⟩ := eqNachE459 κ lam ρ₀ R t hR hκ hl hρ
  have hρ₀ : 0 < ρ₀ := by
    have : 0 < 1 / (R ^ 2 * κ) := by positivity
    linarith
  have hV : 0 < ρ₀ * (2 * Real.pi ^ 2 * R ^ 3) := by positivity
  have h19i : Integrable (fun ξ => t19 κ lam (gNach R) 3 3 (pt3 ξ t)) := by
    simp only [t19_eq']; exact i2.add i3
  have h19 : JN Set.univ (t19 κ lam (gNach R) 3 3) t = -(ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)) := by
    have e : JN Set.univ (t19 κ lam (gNach R) 3 3) t
        = JN Set.univ (t1 κ lam (gNach R) 3 3) t + JN Set.univ (t2 κ (gNach R) 3 3) t := by
      simp only [JN, Measure.restrict_univ, t19_eq']
      exact integral_add i2 i3
    rw [e, v2, v3]; ring
  refine ⟨hV, h19i, h19, ?_, i3, ?_, i4, ?_⟩
  · rw [h19]; intro h; linarith
  · rw [v3]; intro h; linarith
  · rw [v4]; intro h; linarith

/-- The integrand of the ball energy, 𝔘⁴₄ with the paper's premises, as a function of q = x₁² + x₂² + x₃². -/
noncomputable def Gball (κ R q : ℝ) : ℝ := (3 / (R ^ 2 * κ) - q / (4 * κ * R ^ 4)) / wq R q ^ 3

theorem eqBall459 : EqBall459 := by
  intro κ lam ρ₀ R t hR hκ hl hρ
  have hR' := hR.ne'
  have hκ' := hκ.ne'
  have hρ₀ : ρ₀ = 2 / (R ^ 2 * κ) := by
    rw [show (2 : ℝ) / (R ^ 2 * κ) = 2 * (1 / (R ^ 2 * κ)) by ring, ← hρ]; ring
  have hlam : lam / κ = 1 / (R ^ 2 * κ) := by rw [hl, hρ]
  have hf : ∀ ξ, U16 κ lam ρ₀ (gNach R) uRest 3 3 (pt3 ξ t) = Gball κ R (qξ ξ) := by
    intro ξ
    rw [U16_33_pt3 hR' hκ' ξ t, hlam, hρ₀, Gball]
    arith_congr
    ring
  have hball : ∀ r : ℝ, 0 < r → JN (ball3 r) (U16 κ lam ρ₀ (gNach R) uRest 3 3) t
      = 64 * Real.pi * R ^ 2 * r ^ 3 / (κ * (4 * R ^ 2 + r ^ 2) ^ 2) := by
    intro r hr
    rw [JN_ball_radial (Gball κ R) _ t hf hr]
    have hD : ∀ y : ℝ, HasDerivAt (fun s => 16 * R ^ 2 * s ^ 3 / (κ * (4 * R ^ 2 + s ^ 2) ^ 2))
        (y ^ 2 * Gball κ R (y ^ 2)) y := by
      intro y
      have hpos : 0 < 4 * R ^ 2 + y ^ 2 := by positivity
      have h1 : HasDerivAt (fun s => 16 * R ^ 2 * s ^ 3) (16 * R ^ 2 * (3 * y ^ 2)) y := by
        have := (hasDerivAt_pow 3 y).const_mul (16 * R ^ 2)
        convert this using 1; try simp
      have h2 : HasDerivAt (fun s => κ * (4 * R ^ 2 + s ^ 2) ^ 2) (κ * (2 * (4 * R ^ 2 + y ^ 2) * (2 * y))) y := by
        have := (((hasDerivAt_pow 2 y).const_add (4 * R ^ 2)).pow 2).const_mul κ
        convert this using 1; simp; try ring
      convert h1.div h2 (by positivity) using 1
      have hw : wq R (y ^ 2) = (4 * R ^ 2 + y ^ 2) / (4 * R ^ 2) := by unfold wq; field_simp; try ring
      rw [Gball, hw]
      field_simp
      try ring
    have hcont : Continuous (fun y : ℝ => y ^ 2 * Gball κ R (y ^ 2)) := by
      have hw : Continuous fun y : ℝ => wq R (y ^ 2) := by unfold wq; fun_prop
      have hw0 : ∀ y : ℝ, wq R (y ^ 2) ^ 3 ≠ 0 := fun y => (pow_pos (wq_pos R (sq_nonneg y)) 3).ne'
      unfold Gball
      fun_prop (disch := assumption)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hD y) (hcont.intervalIntegrable 0 r)]
    have h0 : 16 * R ^ 2 * (0 : ℝ) ^ 3 / (κ * (4 * R ^ 2 + (0 : ℝ) ^ 2) ^ 2) = 0 := by simp
    rw [h0]
    ring
  refine ⟨hball, ?_⟩
  have hev : (fun r => 64 * Real.pi * R ^ 2 * r ^ 3 / (κ * (4 * R ^ 2 + r ^ 2) ^ 2))
      =ᶠ[atTop] fun r => JN (ball3 r) (U16 κ lam ρ₀ (gNach R) uRest 3 3) t := by
    filter_upwards [eventually_gt_atTop 0] with r hr using (hball r hr).symm
  refine Tendsto.congr' hev ?_
  have hc : Tendsto (fun r : ℝ => 64 * Real.pi * R ^ 2 / κ / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hc
  · filter_upwards [eventually_gt_atTop 0] with r hr
    positivity
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [div_le_div_iff₀ (by positivity) hr]
    have h4 : r ^ 3 * r ≤ (4 * R ^ 2 + r ^ 2) ^ 2 := by nlinarith [sq_nonneg (R ^ 2), sq_nonneg (R * r)]
    calc 64 * Real.pi * R ^ 2 * r ^ 3 * r = (64 * Real.pi * R ^ 2) * (r ^ 3 * r) := by ring
      _ ≤ (64 * Real.pi * R ^ 2) * (4 * R ^ 2 + r ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 64 * Real.pi * R ^ 2 / κ * (κ * (4 * R ^ 2 + r ^ 2) ^ 2) := by field_simp

/-! ### The stereographic chart of the Nachtrag (EqDs459) -/

theorem stPhi_apply (R : ℝ) (ξ : Fin 3 → ℝ) : stPhi R ξ = ![4 * R ^ 2 * ξ 0 / (4 * R ^ 2 + qξ ξ),
    4 * R ^ 2 * ξ 1 / (4 * R ^ 2 + qξ ξ), 4 * R ^ 2 * ξ 2 / (4 * R ^ 2 + qξ ξ),
    R * (qξ ξ - 4 * R ^ 2) / (4 * R ^ 2 + qξ ξ)] := rfl

theorem stPhi_sphere {R : ℝ} (hR : 0 < R) (ξ : Fin 3 → ℝ) : sq4 (stPhi R ξ) = R ^ 2 := by
  have hD : 4 * R ^ 2 + qξ ξ ≠ 0 := by have := qξ_nonneg ξ; positivity
  show (4 * R ^ 2 * ξ 0 / (4 * R ^ 2 + qξ ξ)) ^ 2 + (4 * R ^ 2 * ξ 1 / (4 * R ^ 2 + qξ ξ)) ^ 2
    + (4 * R ^ 2 * ξ 2 / (4 * R ^ 2 + qξ ξ)) ^ 2 + (R * (qξ ξ - 4 * R ^ 2) / (4 * R ^ 2 + qξ ξ)) ^ 2 = R ^ 2
  rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div, div_eq_iff (pow_ne_zero 2 hD)]
  unfold qξ
  ring

theorem stPhi_ne_pole {R : ℝ} (hR : 0 < R) (ξ : Fin 3 → ℝ) : stPhi R ξ ≠ pole R := by
  intro h
  have h3 : R * (qξ ξ - 4 * R ^ 2) / (4 * R ^ 2 + qξ ξ) = R := congrFun h 3
  have hD : 0 < 4 * R ^ 2 + qξ ξ := by have := qξ_nonneg ξ; positivity
  rw [div_eq_iff hD.ne'] at h3
  nlinarith [pow_pos hR 3]

theorem stPhi_inj {R : ℝ} (hR : 0 < R) : Function.Injective (stPhi R) := by
  intro ξ η h
  have hD1 : 0 < 4 * R ^ 2 + qξ ξ := by have := qξ_nonneg ξ; positivity
  have hD2 : 0 < 4 * R ^ 2 + qξ η := by have := qξ_nonneg η; positivity
  have h3 : R * (qξ ξ - 4 * R ^ 2) / (4 * R ^ 2 + qξ ξ) = R * (qξ η - 4 * R ^ 2) / (4 * R ^ 2 + qξ η) :=
    congrFun h 3
  rw [div_eq_div_iff hD1.ne' hD2.ne'] at h3
  have h8 : 8 * R ^ 3 * (qξ ξ - qξ η) = 0 := by linear_combination h3
  have hq : qξ ξ = qξ η := by
    have := (mul_eq_zero.1 h8).resolve_left (by positivity)
    linarith
  have hc : ∀ j : Fin 3, 4 * R ^ 2 * ξ j / (4 * R ^ 2 + qξ ξ) = 4 * R ^ 2 * η j / (4 * R ^ 2 + qξ η) →
      ξ j = η j := by
    intro j hj
    rw [hq, div_left_inj' hD2.ne'] at hj
    exact mul_left_cancel₀ (by positivity) hj
  funext j
  fin_cases j
  · exact hc 0 (congrFun h 0)
  · exact hc 1 (congrFun h 1)
  · exact hc 2 (congrFun h 2)

theorem stPhi_surj {R : ℝ} (hR : 0 < R) (u : Fin 4 → ℝ) (hu : sq4 u = R ^ 2) (hp : u ≠ pole R) :
    ∃ ξ, stPhi R ξ = u := by
  simp only [sq4] at hu
  have hlt : u 3 < R := by
    by_contra hge
    push_neg at hge
    have h3 : u 3 = R := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have hs : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 0 := by rw [h3] at hu; linarith
    have h0 : u 0 ^ 2 = 0 := by linarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 ^ 2 = 0 := by linarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 ^ 2 = 0 := by linarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have e0 := pow_eq_zero_iff two_ne_zero |>.1 h0
    have e1 := pow_eq_zero_iff two_ne_zero |>.1 h1
    have e2 := pow_eq_zero_iff two_ne_zero |>.1 h2
    exact hp (funext fun i => by fin_cases i <;> simp [pole, e0, e1, e2, h3])
  have hs0 : R - u 3 ≠ 0 := (sub_pos.2 hlt).ne'
  have hs : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = (R - u 3) * (R + u 3) := by linear_combination hu
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin 3 → ℝ,
      ξ = ![2 * R * u 0 / (R - u 3), 2 * R * u 1 / (R - u 3), 2 * R * u 2 / (R - u 3)] := ⟨_, rfl⟩
  have hξ0 : ξ 0 = 2 * R * u 0 / (R - u 3) := by rw [hξ]; rfl
  have hξ1 : ξ 1 = 2 * R * u 1 / (R - u 3) := by rw [hξ]; rfl
  have hξ2 : ξ 2 = 2 * R * u 2 / (R - u 3) := by rw [hξ]; rfl
  have hq : qξ ξ = 4 * R ^ 2 * (R + u 3) / (R - u 3) := by
    rw [qξ, hξ0, hξ1, hξ2, div_pow, div_pow, div_pow, ← add_div, ← add_div,
      show (2 * R * u 0) ^ 2 + (2 * R * u 1) ^ 2 + (2 * R * u 2) ^ 2
        = 4 * R ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) by ring, hs,
      div_eq_div_iff (pow_ne_zero 2 hs0) hs0]
    ring
  have hD : 4 * R ^ 2 + qξ ξ = 8 * R ^ 3 / (R - u 3) := by
    rw [hq, eq_div_iff hs0, add_mul, div_mul_cancel₀ _ hs0]
    ring
  have hR3 : (8 * R ^ 3) ≠ 0 := by positivity
  refine ⟨ξ, funext fun i => ?_⟩
  fin_cases i
  · show 4 * R ^ 2 * ξ 0 / (4 * R ^ 2 + qξ ξ) = u 0
    rw [hD, hξ0, div_div_eq_mul_div, div_eq_iff hR3]
    field_simp
    try ring
  · show 4 * R ^ 2 * ξ 1 / (4 * R ^ 2 + qξ ξ) = u 1
    rw [hD, hξ1, div_div_eq_mul_div, div_eq_iff hR3]
    field_simp
    try ring
  · show 4 * R ^ 2 * ξ 2 / (4 * R ^ 2 + qξ ξ) = u 2
    rw [hD, hξ2, div_div_eq_mul_div, div_eq_iff hR3]
    field_simp
    try ring
  · show R * (qξ ξ - 4 * R ^ 2) / (4 * R ^ 2 + qξ ξ) = u 3
    rw [hD, hq, div_div_eq_mul_div, div_eq_iff hR3]
    field_simp
    ring

theorem norm_sq_le_qξ (ξ : Fin 3 → ℝ) : ‖ξ‖ ^ 2 ≤ qξ ξ := by
  have h : ‖ξ‖ ≤ Real.sqrt (qξ ξ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    fin_cases i <;> simp [qξ] <;> nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
  calc ‖ξ‖ ^ 2 ≤ Real.sqrt (qξ ξ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = qξ ξ := Real.sq_sqrt (qξ_nonneg ξ)

theorem tendsto_qξ_cocompact : Tendsto qξ (cocompact (Fin 3 → ℝ)) atTop :=
  tendsto_atTop_mono norm_sq_le_qξ ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)

theorem tendsto_stPhi {R : ℝ} (hR : 0 < R) : Tendsto (stPhi R) (cocompact (Fin 3 → ℝ)) (𝓝 (pole R)) := by
  have hn : Tendsto (fun ξ : Fin 3 → ℝ => ‖ξ‖) (cocompact _) atTop := tendsto_norm_cocompact_atTop
  have hsp : ∀ j : Fin 3, Tendsto (fun ξ : Fin 3 → ℝ => 4 * R ^ 2 * ξ j / (4 * R ^ 2 + qξ ξ)) (cocompact _) (𝓝 0) := by
    intro j
    have hc : Tendsto (fun ξ : Fin 3 → ℝ => 4 * R ^ 2 / ‖ξ‖) (cocompact _) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn
    refine squeeze_zero_norm' ?_ hc
    filter_upwards [hn.eventually_gt_atTop 0] with ξ hξ
    have hD : 0 < 4 * R ^ 2 + qξ ξ := by have := qξ_nonneg ξ; positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hD, abs_of_pos (by positivity : (0 : ℝ) < 4 * R ^ 2),
      div_le_div_iff₀ hD hξ]
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ξ j
    have h2 := norm_sq_le_qξ ξ
    have h3 : |ξ j| * ‖ξ‖ ≤ 4 * R ^ 2 + qξ ξ := by
      nlinarith [abs_nonneg (ξ j), norm_nonneg ξ, mul_le_mul_of_nonneg_right h1 (norm_nonneg ξ)]
    calc 4 * R ^ 2 * |ξ j| * ‖ξ‖ = 4 * R ^ 2 * (|ξ j| * ‖ξ‖) := by ring
      _ ≤ 4 * R ^ 2 * (4 * R ^ 2 + qξ ξ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : Tendsto (fun ξ : Fin 3 → ℝ => R * (qξ ξ - 4 * R ^ 2) / (4 * R ^ 2 + qξ ξ)) (cocompact _) (𝓝 R) := by
    have hd : Tendsto (fun ξ : Fin 3 → ℝ => 8 * R ^ 3 / (4 * R ^ 2 + qξ ξ)) (cocompact _) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_mono (fun ξ => le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 * R ^ 2))
          tendsto_qξ_cocompact)
    have := (tendsto_const_nhds : Tendsto (fun _ : Fin 3 → ℝ => R) (cocompact _) (𝓝 R)).sub hd
    rw [sub_zero] at this
    refine this.congr fun ξ => ?_
    have hD : 0 < 4 * R ^ 2 + qξ ξ := by have := qξ_nonneg ξ; positivity
    rw [eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
    ring
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact hsp 0
  · exact hsp 1
  · exact hsp 2
  · exact h4

theorem hasDerivAt_line_coord (ξ v : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => (ξ + t • v) j) (v j) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (ξ j)
  simp only [id, one_mul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)

theorem hasDerivAt_line_q (ξ v : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => qξ (ξ + t • v)) (2 * (ξ 0 * v 0 + ξ 1 * v 1 + ξ 2 * v 2)) 0 := by
  have h := fun j => (hasDerivAt_line_coord ξ v j).pow 2
  have h3 := ((h 0).add (h 1)).add (h 2)
  unfold qξ
  convert h3 using 1
  simp <;> ring

theorem stPhi_fderiv {R : ℝ} (hR : 0 < R) (ξ v : Fin 3 → ℝ) :
    sq4 (fderiv ℝ (stPhi R) ξ v) = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / wN R (pt3 ξ 0) ^ 2 := by
  have hq0 := qξ_nonneg ξ
  have hDp : 0 < 4 * R ^ 2 + qξ ξ := by positivity
  have e0 : ξ + (0 : ℝ) • v = ξ := by simp
  have hq := hasDerivAt_line_q ξ v
  have hD : HasDerivAt (fun t : ℝ => 4 * R ^ 2 + qξ (ξ + t • v)) (2 * (ξ 0 * v 0 + ξ 1 * v 1 + ξ 2 * v 2)) 0 :=
    hq.const_add _
  have hD0 : 4 * R ^ 2 + qξ (ξ + (0 : ℝ) • v) ≠ 0 := by rw [e0]; exact hDp.ne'
  have hc : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => 4 * R ^ 2 * (ξ + t • v) j / (4 * R ^ 2 + qξ (ξ + t • v)))
      ((4 * R ^ 2 * v j * (4 * R ^ 2 + qξ ξ) - 4 * R ^ 2 * ξ j * (2 * (ξ 0 * v 0 + ξ 1 * v 1 + ξ 2 * v 2)))
        / (4 * R ^ 2 + qξ ξ) ^ 2) 0 := by
    intro j
    have := ((hasDerivAt_line_coord ξ v j).const_mul (4 * R ^ 2)).div hD hD0
    rwa [e0] at this
  have h3 : HasDerivAt (fun t : ℝ => R * (qξ (ξ + t • v) - 4 * R ^ 2) / (4 * R ^ 2 + qξ (ξ + t • v)))
      ((R * (2 * (ξ 0 * v 0 + ξ 1 * v 1 + ξ 2 * v 2)) * (4 * R ^ 2 + qξ ξ)
        - R * (qξ ξ - 4 * R ^ 2) * (2 * (ξ 0 * v 0 + ξ 1 * v 1 + ξ 2 * v 2))) / (4 * R ^ 2 + qξ ξ) ^ 2) 0 := by
    have := ((hq.sub_const (4 * R ^ 2)).const_mul R).div hD hD0
    rwa [e0] at this
  set P := 2 * (ξ 0 * v 0 + ξ 1 * v 1 + ξ 2 * v 2) with hP
  set D := 4 * R ^ 2 + qξ ξ with hDdef
  have hline : HasLineDerivAt ℝ (stPhi R) ![(4 * R ^ 2 * v 0 * D - 4 * R ^ 2 * ξ 0 * P) / D ^ 2,
      (4 * R ^ 2 * v 1 * D - 4 * R ^ 2 * ξ 1 * P) / D ^ 2, (4 * R ^ 2 * v 2 * D - 4 * R ^ 2 * ξ 2 * P) / D ^ 2,
      (R * P * D - R * (qξ ξ - 4 * R ^ 2) * P) / D ^ 2] ξ v := by
    show HasDerivAt (fun t : ℝ => stPhi R (ξ + t • v)) _ 0
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact h3
  have hdiff : DifferentiableAt ℝ (stPhi R) ξ := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i <;> simp only [stPhi] <;> simp <;> fun_prop (disch := positivity)
  rw [← hdiff.lineDeriv_eq_fderiv, hline.lineDeriv, wN_pt3]
  show ((4 * R ^ 2 * v 0 * D - 4 * R ^ 2 * ξ 0 * P) / D ^ 2) ^ 2 + ((4 * R ^ 2 * v 1 * D - 4 * R ^ 2 * ξ 1 * P) / D ^ 2) ^ 2
    + ((4 * R ^ 2 * v 2 * D - 4 * R ^ 2 * ξ 2 * P) / D ^ 2) ^ 2 + ((R * P * D - R * (qξ ξ - 4 * R ^ 2) * P) / D ^ 2) ^ 2
    = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / wq R (qξ ξ) ^ 2
  have hw : wq R (qξ ξ) = D / (4 * R ^ 2) := by
    rw [hDdef, wq]; field_simp; try ring
  rw [hw]
  have hD' : D ≠ 0 := hDp.ne'
  field_simp
  rw [hDdef, hP]
  unfold qξ
  ring

theorem det_gNach (R : ℝ) (x : Pt) : (gNach R x).det ≠ 0 := by
  have hw := (wN_pos R x).ne'
  simp [gNach, Matrix.det_diagonal, Fin.prod_univ_four, hw]

theorem eqDs459 : EqDs459 := fun R hR =>
  ⟨stPhi_sphere hR, stPhi_ne_pole hR, stPhi_inj hR, stPhi_surj hR, tendsto_stPhi hR, stPhi_fderiv hR, det_gNach R⟩

end PartC

section PartD

open Einstein1915.Nov4 (Pt pd ΓJ brJ dlow gd ΓJ_symm compatJ ΓJ_jet gd_symm' inv_symm pd_eq_of_eventuallyEq
  pd_mul differentiableAt_inv canon)
open Einstein1916.Grundlage (sqrtg chr23 gup gup_apply gup_symm chr23_eq_chr diff_sqrtg sqrtg_log_deriv g_dgup
  sqrtg_pos sqrtg_mul_self)

/-! ## (19a) at a jet -/

/-- The algebra of (19a): with 𝔤^{μν}_α written through the derivative γ of the symbols (the compatibility relation and
its trace), the first variation of the bracket is the right side of (19a) against the variation. -/
theorem alg19a (G : Fin 4 → Fin 4 → ℝ) (Γ γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hG : ∀ a b, G a b = G b a) (hΓ : ∀ a b c, Γ a b c = Γ b a c) (hγ : ∀ a b c, γ a b c = γ b a c) :
    ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * (γ μ α β * Γ ν β α + Γ μ α β * γ ν β α - γ μ ν α * Γ α β β - Γ μ ν α * γ α β β)
      = ∑ α, ∑ μ, ∑ ν, (Γ μ ν α - 1 / 2 * ((∑ β, Γ μ β β) * dl α ν + (∑ β, Γ ν β β) * dl α μ))
          * ((∑ ρ, (γ α ρ μ * G ρ ν + γ α ρ ν * G μ ρ)) - G μ ν * ∑ β, γ α β β) := by
  obtain ⟨g10, g20, g30, g21, g31, g32⟩ := canon G hG
  obtain ⟨c10, c20, c30, c21, c31, c32⟩ := canon Γ fun a b => funext (hΓ a b)
  obtain ⟨d10, d20, d30, d21, d31, d32⟩ := canon γ fun a b => funext (hγ a b)
  simp only [Fin.sum_univ_four, dl, Fin.isValue, Fin.reduceEq, ↓reduceIte, g10, g20, g30, g21, g31, g32,
    c10, c20, c30, c21, c31, c32, d10, d20, d30, d21, d31, d32]
  ring

/-- The trace of the compatibility relation: Σ g_ρτ 𝔤-free (Σ_κ γ^ρ_ακ g^{κτ} + γ^τ_ακ g^{ρκ}) = 2 Σ_κ γ^κ_ακ. -/
theorem trace_compat (G Gi : Matrix (Fin 4) (Fin 4) ℝ) (γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (α : Fin 4)
    (h1 : ∀ ρ κ, ∑ τ, Gi ρ τ * G κ τ = if ρ = κ then 1 else 0)
    (h2 : ∀ τ κ, ∑ ρ, Gi ρ τ * G ρ κ = if τ = κ then 1 else 0) :
    ∑ ρ, ∑ τ, Gi ρ τ * ∑ κ, (γ α κ ρ * G κ τ + γ α κ τ * G ρ κ) = 2 * ∑ κ, γ α κ κ := by
  calc ∑ ρ, ∑ τ, Gi ρ τ * ∑ κ, (γ α κ ρ * G κ τ + γ α κ τ * G ρ κ)
      = ∑ ρ, ∑ κ, γ α κ ρ * (∑ τ, Gi ρ τ * G κ τ) + ∑ τ, ∑ κ, γ α κ τ * (∑ ρ, Gi ρ τ * G ρ κ) := by
        simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
        arith_congr
        · refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun τ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ρ _ => by ring
    _ = 2 * ∑ κ, γ α κ κ := by
        simp only [h1, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
        ring

theorem DJ_line (A : Matrix (Fin 4) (Fin 4) ℝ) (B E : Fin 4 → Fin 4 → Fin 4 → ℝ) (ε : ℝ) :
    DJ A (fun α μ ν => B α μ ν + ε * E α μ ν) = fun c μ ν => DJ A B c μ ν + ε * DJ A E c μ ν := by
  funext c μ ν
  simp only [DJ, Fin.sum_univ_four]
  ring

theorem ΓJ_line (G : Matrix (Fin 4) (Fin 4) ℝ) (D E : Fin 4 → Fin 4 → Fin 4 → ℝ) (ε : ℝ) (μ ν σ : Fin 4) :
    ΓJ G (fun c a b => D c a b + ε * E c a b) μ ν σ = ΓJ G D μ ν σ + ε * ΓJ G E μ ν σ := by
  simp only [ΓJ, brJ, dlow, Fin.sum_univ_four]
  ring

theorem chrJ_line (A : Matrix (Fin 4) (Fin 4) ℝ) (B E : Fin 4 → Fin 4 → Fin 4 → ℝ) (ε : ℝ) (μ ν α : Fin 4) :
    chrJ A (fun α μ ν => B α μ ν + ε * E α μ ν) μ ν α
      = -(ΓJ (GJ A) (DJ A B) μ ν α + ε * ΓJ (GJ A) (DJ A E) μ ν α) := by
  rw [chrJ, DJ_line, ΓJ_line]

theorem hasDerivAt_PJ_line (A : Matrix (Fin 4) (Fin 4) ℝ) (B E Γ γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hlin : ∀ (ε : ℝ) μ ν α, chrJ A (fun α μ ν => B α μ ν + ε * E α μ ν) μ ν α = -(Γ μ ν α + ε * γ μ ν α)) :
    HasDerivAt (fun ε : ℝ => PJ A (fun α μ ν => B α μ ν + ε * E α μ ν))
      (∑ μ, ∑ ν, ∑ α, ∑ β, GJ A μ ν
        * (γ μ α β * Γ ν β α + Γ μ α β * γ ν β α - γ μ ν α * Γ α β β - Γ μ ν α * γ α β β)) 0 := by
  have hc : ∀ μ ν α, HasDerivAt (fun ε : ℝ => -(Γ μ ν α + ε * γ μ ν α)) (-γ μ ν α) 0 := fun μ ν α => by
    have h2 := (((hasDerivAt_id' (0 : ℝ)).mul_const (γ μ ν α)).const_add (Γ μ ν α)).fun_neg
    rw [one_mul] at h2
    exact h2
  have h := HasDerivAt.fun_sum (u := univ) fun μ _ => HasDerivAt.fun_sum (u := univ) fun ν _ =>
    HasDerivAt.fun_sum (u := univ) fun α _ => HasDerivAt.fun_sum (u := univ) fun β _ =>
      (((hc μ α β).fun_mul (hc ν β α)).fun_sub ((hc μ ν α).fun_mul (hc α β β))).const_mul (GJ A μ ν)
  have e : (fun ε : ℝ => PJ A (fun α μ ν => B α μ ν + ε * E α μ ν)) = fun ε : ℝ => ∑ μ, ∑ ν, ∑ α, ∑ β,
      GJ A μ ν * ((-(Γ μ α β + ε * γ μ α β)) * (-(Γ ν β α + ε * γ ν β α))
        - (-(Γ μ ν α + ε * γ μ ν α)) * (-(Γ α β β + ε * γ α β β))) := by
    funext ε
    simp only [PJ, hlin]
  rw [e]
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun β _ => ?_
  ring

/-- The variation of the 𝔤^{μν}_α through the derivative γ of the symbols: E = √−g (compat(γ) − 𝔤 Σ_β γ^β_αβ). -/
theorem E_rep (A : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ) (hs0 : sJ A ≠ 0)
    (hGs : ∀ μ ν, GJ A μ ν = GJ A ν μ) (hGdet : (GJ A).det ≠ 0) (hE : ∀ α μ ν, E α μ ν = E α ν μ)
    (α μ ν : Fin 4) :
    E α μ ν = sJ A * ((∑ ρ, (ΓJ (GJ A) (DJ A E) α ρ μ * GJ A ρ ν + ΓJ (GJ A) (DJ A E) α ρ ν * GJ A μ ρ))
      - GJ A μ ν * ∑ β, ΓJ (GJ A) (DJ A E) α β β) := by
  have hDs : ∀ c μ ν, DJ A E c μ ν = DJ A E c ν μ := fun c μ ν => by simp only [DJ, hE c μ ν, hGs μ ν]
  have hcomp := compatJ (GJ A) (DJ A E) hGdet hGs hDs
  have hu : IsUnit (GJ A).det := isUnit_iff_ne_zero.2 hGdet
  have hGis := inv_symm hGs
  have h1 : ∀ ρ κ, ∑ τ, (GJ A)⁻¹ ρ τ * GJ A κ τ = if ρ = κ then 1 else 0 := fun ρ κ => by
    rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul (GJ A) hu, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun τ _ => by rw [hGs κ τ]
  have h2 : ∀ τ κ, ∑ ρ, (GJ A)⁻¹ ρ τ * GJ A ρ κ = if τ = κ then 1 else 0 := fun τ κ => by
    rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul (GJ A) hu, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun ρ _ => by rw [hGis ρ τ]
  have hfour : ∑ ρ, ∑ τ, (GJ A)⁻¹ ρ τ * GJ A ρ τ = 4 := by
    simp only [h1, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hrep : E α μ ν = sJ A * DJ A E α μ ν + 1 / 2 * GJ A μ ν * ∑ a, ∑ b, (GJ A)⁻¹ a b * E α a b := by
    rw [DJ, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
    ring
  have htr1 : ∑ ρ, ∑ τ, (GJ A)⁻¹ ρ τ * DJ A E α ρ τ
      = -(sJ A)⁻¹ * ∑ a, ∑ b, (GJ A)⁻¹ a b * E α a b := by
    have e : ∀ ρ τ, (GJ A)⁻¹ ρ τ * DJ A E α ρ τ = (sJ A)⁻¹ * ((GJ A)⁻¹ ρ τ * E α ρ τ)
        - (sJ A)⁻¹ * (1 / 2) * (∑ a, ∑ b, (GJ A)⁻¹ a b * E α a b) * ((GJ A)⁻¹ ρ τ * GJ A ρ τ) := by
      intro ρ τ
      simp only [DJ]
      ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hfour]
    ring
  have htr2 : ∑ ρ, ∑ τ, (GJ A)⁻¹ ρ τ * DJ A E α ρ τ = 2 * ∑ β, ΓJ (GJ A) (DJ A E) α β β := by
    simp only [hcomp α]
    exact trace_compat (GJ A) (GJ A)⁻¹ (ΓJ (GJ A) (DJ A E)) α h1 h2
  have ht : ∑ a, ∑ b, (GJ A)⁻¹ a b * E α a b = -(sJ A) * (2 * ∑ β, ΓJ (GJ A) (DJ A E) α β β) := by
    rw [← htr2, htr1]
    field_simp
  rw [hrep, ht, hcomp α μ ν]
  ring

theorem eq19a_jet (κ lam : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (B E : Fin 4 → Fin 4 → Fin 4 → ℝ) (hκ : κ ≠ 0)
    (hA : A.det < 0) (hAs : ∀ μ ν, A μ ν = A ν μ) (hB : ∀ α μ ν, B α μ ν = B α ν μ)
    (hE : ∀ α μ ν, E α μ ν = E α ν μ) :
    HasDerivAt (fun ε : ℝ => GsJ κ lam A (fun α μ ν => B α μ ν + ε * E α μ ν))
      (∑ α, ∑ μ, ∑ ν, rhs19aJ κ A B μ ν α * E α μ ν) 0 := by
  have hs : 0 < sJ A := Real.sqrt_pos.2 (by linarith)
  have hs0 := hs.ne'
  have hGs : ∀ μ ν, GJ A μ ν = GJ A ν μ := fun μ ν => by simp [GJ, hAs μ ν]
  have hGdet : (GJ A).det ≠ 0 := by
    rw [GJ, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs0)) hA.ne
  have hDB : ∀ c μ ν, DJ A B c μ ν = DJ A B c ν μ := fun c μ ν => by simp only [DJ, hB c μ ν, hGs μ ν]
  have hDE : ∀ c μ ν, DJ A E c μ ν = DJ A E c ν μ := fun c μ ν => by simp only [DJ, hE c μ ν, hGs μ ν]
  have hP := hasDerivAt_PJ_line A B E (ΓJ (GJ A) (DJ A B)) (ΓJ (GJ A) (DJ A E))
    (fun ε μ ν α => chrJ_line A B E ε μ ν α)
  have hG := ((hP.const_mul (sJ A)).const_mul (1 / κ)).add_const (2 * lam / κ * sJ A)
  refine hG.congr_deriv ?_
  have hrhs : ∀ μ ν α, rhs19aJ κ A B μ ν α = 1 / κ * (ΓJ (GJ A) (DJ A B) μ ν α
      - 1 / 2 * ((∑ β, ΓJ (GJ A) (DJ A B) μ β β) * dl α ν + (∑ β, ΓJ (GJ A) (DJ A B) ν β β) * dl α μ)) := by
    intro μ ν α
    simp only [rhs19aJ, chrJ, Finset.sum_neg_distrib]
    ring
  simp only [hrhs, E_rep A E hs0 hGs hGdet hE]
  rw [alg19a (GJ A) (ΓJ (GJ A) (DJ A B)) (ΓJ (GJ A) (DJ A E)) hGs (ΓJ_symm _ _ hDB) (ΓJ_symm _ _ hDE)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-! ## (19a) along a field -/

theorem eq19a_field (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (hU : IsOpen U)
    (hy : y ∈ U) (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun z => g z μ ν) U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hneg : ∀ z ∈ U, (g z).det < 0) :
    (∀ μ ν, gfM g y μ ν = gfM g y ν μ) ∧ (gfM g y).det < 0 ∧ (∀ α μ ν, gfdJ g y α μ ν = gfdJ g y α ν μ) ∧
    GsJ κ lam (gfM g y) (gfdJ g y) = Gstar κ lam g y ∧
    ∀ μ ν α, rhs19aJ κ (gfM g y) (gfdJ g y) μ ν α = dG19a κ g y μ ν α := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hneg z hz).ne
  have hsy := hs y hy
  have hn := hneg y hy
  have hd := hn.ne
  have hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y :=
    fun μ ν => ((hC1 μ ν).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hs0 := sqrtg_pos hn
  have hss := sqrtg_mul_self hn
  have hu : IsUnit (g y).det := isUnit_iff_ne_zero.2 hd
  have hgup : gup (g y) = (g y)⁻¹ := by
    ext μ ν
    rw [gup_apply, inv_symm hsy]
  have hM : gfM g y = sqrtg g y • (g y)⁻¹ := by
    ext μ ν
    simp [gfM, gf, hgup]
  have hMdet : (gfM g y).det = (g y).det := by
    rw [hM, Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin,
      show sqrtg g y ^ 4 = (sqrtg g y * sqrtg g y) ^ 2 by ring, hss]
    field_simp
  have hsJ : sJ (gfM g y) = sqrtg g y := by rw [sJ, hMdet]; rfl
  have hGJ : GJ (gfM g y) = (g y)⁻¹ := by
    rw [GJ, hsJ, hM, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  have hGJi : (GJ (gfM g y))⁻¹ = g y := by
    rw [hGJ]
    exact Matrix.nonsing_inv_nonsing_inv _ hu
  have hgupd : ∀ μ ν, DifferentiableAt ℝ (fun z => gup (g z) μ ν) y := fun μ ν => by
    rw [show (fun z => gup (g z) μ ν) = fun z => (g z)⁻¹ ν μ from funext fun z => gup_apply (g z) μ ν]
    exact differentiableAt_inv hg hd ν μ
  have hpg : ∀ c μ ν, pd (fun z => gup (g z) μ ν) c y = gd g c y μ ν := fun c μ ν => by
    rw [show (fun z => gup (g z) μ ν) = fun z => (g z)⁻¹ ν μ from funext fun z => gup_apply (g z) μ ν]
    exact gd_symm' hU hs hy c ν μ
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → ℝ, ∀ c, L c = ∑ μ, ∑ ν, gup (g y) μ ν * pd (fun z => g z μ ν) c y :=
    ⟨_, fun c => rfl⟩
  have hsq : ∀ c, pd (sqrtg g) c y = sqrtg g y * (1 / 2 * L c) := fun c => by
    rw [hL, ← sqrtg_log_deriv hg hn c]
    field_simp
  have hgfd : ∀ c μ ν, gfdJ g y c μ ν = sqrtg g y * gd g c y μ ν + gup (g y) μ ν * (sqrtg g y * (1 / 2 * L c)) := by
    intro c μ ν
    have h1 : gfdJ g y c μ ν = pd (fun z => sqrtg g z * gup (g z) μ ν) c y := rfl
    rw [h1, pd_mul (diff_sqrtg hg hn) (hgupd μ ν) c, hsq c, hpg c μ ν]
  have hgg : ∀ c, ∑ ρ, ∑ τ, g y ρ τ * gd g c y ρ τ = -L c := fun c => by
    have h : ∑ μ, ∑ ν, g y μ ν * pd (fun z => gup (g z) μ ν) c y
        = -∑ μ, ∑ ν, gup (g y) μ ν * pd (fun z => g z μ ν) c y := g_dgup hg hd (Pi.single c 1)
    simp only [hpg] at h
    rw [hL, h]
  have hg4 : ∑ ρ, ∑ τ, g y ρ τ * gup (g y) ρ τ = 4 := by
    have : ∀ ρ, ∑ τ, g y ρ τ * gup (g y) ρ τ = 1 := fun ρ => by
      simp only [gup_apply]
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu, Matrix.one_apply_eq]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hsum : ∀ c, ∑ ρ, ∑ τ, g y ρ τ * gfdJ g y c ρ τ = sqrtg g y * L c := fun c => by
    have e : ∀ ρ τ, g y ρ τ * gfdJ g y c ρ τ = sqrtg g y * (g y ρ τ * gd g c y ρ τ)
        + sqrtg g y * (1 / 2 * L c) * (g y ρ τ * gup (g y) ρ τ) := by
      intro ρ τ
      rw [hgfd]
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hgg, hg4]
    ring
  have hDJ : DJ (gfM g y) (gfdJ g y) = fun c => gd g c y := by
    funext c μ ν
    simp only [DJ, hsJ, hGJi, hsum]
    rw [hGJ, hgfd c μ ν, show gup (g y) μ ν = (g y)⁻¹ μ ν by rw [hgup]]
    field_simp
    ring
  have hchr : ∀ μ ν α, chrJ (gfM g y) (gfdJ g y) μ ν α = chr23 g μ ν α y := fun μ ν α => by
    rw [chrJ, hGJ, hDJ, ΓJ_jet hU hC1 hs hdet hy, chr23_eq_chr hsy]
    simp only [Einstein1915.Nov4.Γ, neg_neg]
  have hP : PJ (gfM g y) (gfdJ g y) = Pbr g y := by
    simp only [PJ, Pbr, hchr, hGJ, hgup]
  refine ⟨fun μ ν => ?_, by rw [hMdet]; exact hn, fun α μ ν => ?_, ?_, fun μ ν α => ?_⟩
  · simp only [gfM, Matrix.of_apply, gf, gup_symm (g y) hsy μ ν]
  · show pd (fun z => gf g z μ ν) α y = pd (fun z => gf g z ν μ) α y
    exact pd_eq_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hy] with z hz
      simp only [gf, gup_symm (g z) (hs z hz) μ ν]) α
  · simp only [GsJ, Gstar, GstarP, GstarL, hsJ, hP]
  · simp only [rhs19aJ, dG19a, hchr]

theorem eq19a : Eq19a :=
  ⟨fun κ lam A B E hκ hA hAs hB hE => eq19a_jet κ lam A B E hκ hA hAs hB hE,
    fun κ lam g U y hU hy hC1 hs hneg => eq19a_field κ lam g U y hU hy hC1 hs hneg⟩

end PartD

/-! ## Further lemmas -/

section PartE

/-- The two charts side by side (not printed). -/
theorem two_charts (κ lam ρ₀ R t : ℝ) (hR : 0 < R) (hκ : 0 < κ) (h1 : lam / κ = ρ₀ / 2)
    (h2 : ρ₀ / 2 = 1 / (R ^ 2 * κ)) :
    Ipol (Tfr (gPol R) uRest ρ₀ 3 3) t = JN Set.univ (Tfr (gNach R) uRest ρ₀ 3 3) t ∧
    Ipol (t1 κ lam (gPol R) 3 3) t = JN Set.univ (t1 κ lam (gNach R) 3 3) t ∧
    Ipol (t2 κ (gPol R) 3 3) t - JN Set.univ (t2 κ (gNach R) 3 3) t = ρ₀ * (2 * Real.pi ^ 2 * R ^ 3) ∧
    J4pol κ lam ρ₀ R t = ρ₀ * (2 * Real.pi ^ 2 * R ^ 3) ∧
    JN Set.univ (U16 κ lam ρ₀ (gNach R) uRest 3 3) t = 0 ∧
    0 < ρ₀ * (2 * Real.pi ^ 2 * R ^ 3) := by
  obtain ⟨-, -, hP⟩ := eq21 κ lam ρ₀ R t hR hκ
  obtain ⟨pJ, pT, -, pt2⟩ := hP h1 h2
  obtain ⟨-, nT, -, nt1, -, nt2, -, nU⟩ := eqNachE459 κ lam ρ₀ R t hR hκ h1 h2
  have hpos := (nachLast459 κ lam ρ₀ R t hR hκ h1 h2).1
  have ht1 : Ipol (t1 κ lam (gPol R) 3 3) t = 1 / 2 * (ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)) := by
    have e : Ipol (t1 κ lam (gPol R) 3 3) t = Ipol (fun x => (lam / κ * R ^ 3 * Real.sin (x 0) ^ 2
        - 0 * Real.cos (x 0) ^ 2) * Real.sin (x 1)) t := by
      refine Ipol_congr fun x hx => ?_
      rw [t1_eq κ lam _ x 3 3 hκ.ne', sqrtg_pol hR (boxP_sin hx).2]
      simp [arr18, sgPol]
      ring
    rw [e, Ipol_form, h1]
    ring
  refine ⟨by rw [pT, nT], by rw [ht1, nt1], by rw [pt2, nt2]; ring, pJ, nU, hpos⟩

/-- Control: (20) without (18) (`Upol` at λ = 0), the spatial divergences for σ = 1, 2 in closed form. -/
theorem ctrl_no_t1 (κ ρ₀ R : ℝ) (x : Pt) :
    pd (fun z => Upol κ 0 ρ₀ R z 0 0) 0 x + pd (fun z => Upol κ 0 ρ₀ R z 0 1) 1 x
        + pd (fun z => Upol κ 0 ρ₀ R z 0 2) 2 x
      = -(2 * (R / κ)) * Real.sin (x 0) * Real.cos (x 0) * Real.sin (x 1) ∧
    pd (fun z => Upol κ 0 ρ₀ R z 1 0) 0 x + pd (fun z => Upol κ 0 ρ₀ R z 1 1) 1 x
        + pd (fun z => Upol κ 0 ρ₀ R z 1 2) 2 x
      = -(R / κ) * Real.sin (x 0) ^ 2 * Real.cos (x 1) := by
  constructor
  · rw [Upol_00, Upol_zero κ 0 ρ₀ R 0 1 (by decide), Upol_zero κ 0 ρ₀ R 0 2 (by decide), pd_const, pd_const,
      pdA, if_pos rfl, if_neg (by decide)]
    ring
  · rw [Upol_10, Upol_11, Upol_zero κ 0 ρ₀ R 1 2 (by decide), pd_const, pdS, pdA, if_pos rfl, if_neg (by decide),
      if_neg (by decide), if_pos rfl]
    simp only [cA]
    ring

/-- Control: at the interior point (π/4, π/2) the σ = 1 divergence of (20) without (18) is −R/ϰ ≠ 0. -/
theorem ctrl_no_t1_ne {κ R : ℝ} (hR : 0 < R) (hκ : κ ≠ 0) (ρ₀ c t : ℝ) :
    let x : Pt := ![Real.pi / 4, Real.pi / 2, c, t]
    0 < x 0 ∧ x 0 < Real.pi ∧ 0 < x 1 ∧ x 1 < Real.pi ∧
    pd (fun z => Upol κ 0 ρ₀ R z 0 0) 0 x + pd (fun z => Upol κ 0 ρ₀ R z 0 1) 1 x
        + pd (fun z => Upol κ 0 ρ₀ R z 0 2) 2 x = -(R / κ) ∧ -(R / κ) ≠ 0 := by
  intro x
  have h0 : x 0 = Real.pi / 4 := rfl
  have h1 : x 1 = Real.pi / 2 := rfl
  have hpi := Real.pi_pos
  refine ⟨by rw [h0]; positivity, by rw [h0]; linarith, by rw [h1]; positivity, by rw [h1]; linarith, ?_,
    neg_ne_zero.2 (div_ne_zero hR.ne' hκ)⟩
  rw [(ctrl_no_t1 κ ρ₀ R x).1, h0, h1, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-(R / κ) / 2) * hs

/-- Control: the p. 457 integrand with the sign of (20)'s (4,4) entry reversed integrates to 2ρ₀V ≠ ρ₀V. -/
theorem ctrl_flip44 (κ lam ρ₀ R t : ℝ) (hR : 0 < R) (hκ : 0 < κ) (h1 : lam / κ = ρ₀ / 2)
    (h2 : ρ₀ / 2 = 1 / (R ^ 2 * κ)) :
    Ipol (fun x => ρ₀ * sgPol R x + lam / κ * sgPol R x + R / κ * Real.cos (x 0) ^ 2 * Real.sin (x 1)) t
      = 2 * (ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)) ∧
    2 * (ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)) ≠ ρ₀ * (2 * Real.pi ^ 2 * R ^ 3) := by
  have hpos := (nachLast459 κ lam ρ₀ R t hR hκ h1 h2).1
  have hRk : R / κ = ρ₀ / 2 * R ^ 3 := by
    rw [h2]
    field_simp
  have e : (fun x : Pt => ρ₀ * sgPol R x + lam / κ * sgPol R x + R / κ * Real.cos (x 0) ^ 2 * Real.sin (x 1))
      = fun x => ((ρ₀ + lam / κ) * R ^ 3 * Real.sin (x 0) ^ 2 - (-(R / κ)) * Real.cos (x 0) ^ 2) * Real.sin (x 1) := by
    funext x
    simp only [sgPol]
    ring
  refine ⟨?_, fun h => hpos.ne' (by linarith)⟩
  rw [e, Ipol_form, h1, hRk]
  ring

/-- Control: a function that is not integrable over ℝ³ (the constant 1) has Bochner integral 0 there. -/
theorem ctrl_junk (t : ℝ) :
    ¬ Integrable (fun ξ : Fin 3 → ℝ => (fun _ : Pt => (1 : ℝ)) (pt3 ξ t)) ∧
    JN Set.univ (fun _ : Pt => (1 : ℝ)) t = 0 := by
  have hU : (volume : Measure (Fin 3 → ℝ)) Set.univ = ⊤ := by
    rw [MeasureTheory.volume_pi, ← Set.pi_univ, Measure.pi_pi]
    simp
  have hni : ¬ Integrable (fun _ : Fin 3 → ℝ => (1 : ℝ)) := by
    rw [integrable_const_iff]
    simp [isFiniteMeasure_iff, hU]
  refine ⟨hni, ?_⟩
  simp only [JN, Measure.restrict_univ]
  exact integral_undef hni

end PartE

end Einstein1918.Energiesatz
