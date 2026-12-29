import EinsteinFormal.EinsteinRosen1935.Cleared76c
import EinsteinFormal.EinsteinRosen1935.Proofs76
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Proofs for Einstein & Rosen (1935), § 1 and § 2: the field equations without denominators, leg 76c

* `eqClearedRicci1935`
* `eqHomogeneousField1935`
* `eqBridgeField1935`
-/

set_option autoImplicit false

namespace Einstein1935.EinsteinRosen

open Matrix Finset Filter Topology
open EinsteinFormal.Core

/-! ## 1. The metrics `diag(−1, −1, −1, f(x₁))` -/

private noncomputable def gStat (f : ℝ → ℝ) : MetricField 4 := fun x => Matrix.diagonal ![-1, -1, -1, f (x 0)]

private lemma adj_gStat (f : ℝ → ℝ) (z : Point 4) :
    (gStat f z).adjugate = Matrix.diagonal ![f (z 0), f (z 0), f (z 0), -1] := by
  have e0 : (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have e1 : (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have e2 : (univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have e3 : (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  rw [gStat, Matrix.adjugate_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [e0, e1, e2, e3]

private lemma det_gStat (f : ℝ → ℝ) (z : Point 4) : (gStat f z).det = -f (z 0) := by
  simp [gStat, Matrix.det_diagonal, Fin.prod_univ_four]

private lemma pderiv_gStat {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (μ ν c : Fin 4) (z : Point 4) :
    pderiv (fun y => gStat f y μ ν) c z = if μ = 3 ∧ ν = 3 ∧ c = 0 then f' (z 0) else 0 := by
  by_cases h : μ = 3 ∧ ν = 3
  · obtain ⟨rfl, rfl⟩ := h
    have : (fun y : Point 4 => gStat f y 3 3) = fun y => f (y 0) := by funext y; simp [gStat]
    rw [this, pderiv_coord 0 c z (hf (z 0))]; simp
  · have : ∃ k : ℝ, (fun y : Point 4 => gStat f y μ ν) = fun _ => k := by
      refine ⟨gStat f 0 μ ν, ?_⟩
      funext y
      fin_cases μ <;> fin_cases ν <;> simp_all [gStat, Matrix.diagonal]
    obtain ⟨k, hk⟩ := this
    rw [hk, pderiv_const, ite_eq_right (fun hh => h ⟨hh.1, hh.2.1⟩)]

private lemma chrStar_gStat {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (μ ν σ : Fin 4) (z : Point 4) :
    chrStar (gStat f) μ ν σ z =
      if σ = 3 ∧ ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) then -(1 / 2) * f' (z 0)
      else if σ = 0 ∧ μ = 3 ∧ ν = 3 then -(1 / 2) * (f (z 0) * f' (z 0)) else 0 := by
  simp only [chrStar, christoffel1, pderiv_gStat hf, adj_gStat]
  fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> simp [Matrix.diagonal]; ring

private lemma star_gStat_00 {f f' f'' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : ∀ s, HasDerivAt f' (f'' s) s)
    (x : Point 4) : ricciStar (gStat f) x 0 0 = f (x 0) * f'' (x 0) / 2 - f' (x 0) ^ 2 / 4 := by
  have h0 : ∀ ρ, chrStar (gStat f) 0 0 ρ = fun _ => 0 := by
    intro ρ; funext z; rw [chrStar_gStat hf]; fin_cases ρ <;> simp
  have h1 : ∀ ρ : Fin 4, ρ ≠ 3 → chrStar (gStat f) 0 ρ ρ = fun _ => 0 := by
    intro ρ hρ; funext z; rw [chrStar_gStat hf]; fin_cases ρ <;> simp_all
  have h3 : chrStar (gStat f) 0 3 3 = fun z => (fun s => -(1 / 2) * f' s) (z 0) := by
    funext z; rw [chrStar_gStat hf]; simp
  have hd : ∀ c, pderiv (fun z : Point 4 => (gStat f z).det) c x = if c = 0 then -f' (x 0) else 0 := by
    intro c
    simp only [det_gStat]
    exact pderiv_coord 0 c x (hf (x 0)).neg
  simp only [ricciStar, Fin.sum_univ_four, h0, h1 1 (by decide), h1 2 (by decide)]
  simp only [clearedDeriv, hd, h3, pderiv_const, pderiv_coord 0 _ x ((hf' (x 0)).const_mul (-(1 / 2)))]
  simp only [chrStar_gStat hf, det_gStat]
  simp
  ring

private lemma gHom_eq (α : ℝ) : gHom α = gStat fun s => α ^ 2 * s ^ 2 := rfl

private lemma gLin_eq : gLin = gStat fun s => s := rfl

theorem eqClearedRicci1935 : EqClearedRicci1935 := by
  refine ⟨fun n μ ν => ⟨ricP μ ν, fun g x hg => eval_ricP hg μ ν⟩, fun n g x hg hd μ ν => star_eq hg hd μ ν,
    fun n g x hg hr hd μ ν => star_zero hg hr hd μ ν, fun x hx => ⟨?_, ?_⟩⟩
  · rw [gLin_eq, det_gStat, hx, neg_zero]
  · rw [gLin_eq, star_gStat_00 (f' := fun _ => 1) (f'' := fun _ => 0) (fun s => hasDerivAt_id' s) (fun s => hasDerivAt_const s 1), hx]
    norm_num

/-! ## 2. The metric (1) -/

private lemma hasDeriv_hom (α s : ℝ) : HasDerivAt (fun s : ℝ => α ^ 2 * s ^ 2) (2 * α ^ 2 * s) s := by
  convert ((hasDerivAt_id' s).pow 2).const_mul (α ^ 2) using 1; ring

private lemma c2_gHom (α : ℝ) (x : Point 4) : MetricC2At (gHom α) x := by
  intro μ ν
  fin_cases μ <;> fin_cases ν <;> simp [gHom, Matrix.diagonal] <;> fun_prop

/-- The Christoffel symbols of (1) for `x₁ ≠ 0`. -/
private noncomputable def chrH (α : ℝ) (μ ν σ : Fin 4) (s : ℝ) : ℝ :=
  if σ = 3 ∧ ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) then s⁻¹ else if σ = 0 ∧ μ = 3 ∧ ν = 3 then α ^ 2 * s else 0

private noncomputable def dchrH (α : ℝ) (μ ν σ : Fin 4) (s : ℝ) : ℝ :=
  if σ = 3 ∧ ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) then -(s ^ 2)⁻¹ else if σ = 0 ∧ μ = 3 ∧ ν = 3 then α ^ 2 else 0

private lemma chr2_gHom {α : ℝ} (hα : α ≠ 0) {z : Point 4} (hz : z 0 ≠ 0) (μ ν σ : Fin 4) :
    christoffel2 (gHom α) μ ν σ z = chrH α μ ν σ (z 0) := by
  rw [chr2_eq]
  simp only [gHom_eq, det_gStat, chrStar_gStat (hasDeriv_hom α), chrH]
  split_ifs
  · field_simp
  · field_simp
  · simp

private lemma pderiv_chr2_gHom {α : ℝ} (hα : α ≠ 0) {x : Point 4} (hx : x 0 ≠ 0) (μ ν σ c : Fin 4) :
    pderiv (christoffel2 (gHom α) μ ν σ) c x = if c = 0 then dchrH α μ ν σ (x 0) else 0 := by
  have hev : christoffel2 (gHom α) μ ν σ =ᶠ[𝓝 x] fun z => chrH α μ ν σ (z 0) := by
    filter_upwards [(isOpen_ne.preimage (continuous_apply (0 : Fin 4))).mem_nhds hx] with z hz
    exact chr2_gHom hα hz μ ν σ
  have hd : HasDerivAt (chrH α μ ν σ) (dchrH α μ ν σ (x 0)) (x 0) := by
    unfold chrH dchrH
    split_ifs
    · exact hasDerivAt_inv hx
    · simpa using (hasDerivAt_id' (x 0)).const_mul (α ^ 2)
    · exact hasDerivAt_const _ _
  rw [pderiv_congr_nhds hev, pderiv_coord 0 c x hd]

private lemma riemann_gHom {α : ℝ} (hα : α ≠ 0) {x : Point 4} (hx : x 0 ≠ 0) (i k l m : Fin 4) :
    riemann (gHom α) x i k l m = 0 := by
  simp only [riemann, pderiv_chr2_gHom hα hx, chr2_gHom hα hx, Fin.sum_univ_four]
  fin_cases i <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> simp [chrH, dchrH] <;> field_simp <;> ring

theorem eqHomogeneousField1935 : EqHomogeneousField1935 := by
  intro α hα x
  have hdet : ∀ z : Point 4, (gHom α z).det = -(α ^ 2 * z 0 ^ 2) := fun z => by rw [gHom_eq, det_gStat]
  have hdet0 : ∀ z : Point 4, (gHom α z).det = 0 ↔ z 0 = 0 := fun z => by rw [hdet]; simp [hα]
  have hric : ∀ z : Point 4, z 0 ≠ 0 → ∀ k l : Fin 4, ricci (gHom α) z k l = 0 := fun z hz k l => by
    simp only [ricci, riemann_gHom hα hz, Finset.sum_const_zero]
  refine ⟨hdet x, hdet0 x, fun hx => ⟨riemann_gHom hα hx, hric x hx⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine star_zero (c2_gHom α x) (Eventually.of_forall fun z hz => hric z fun h => hz ((hdet0 z).2 h)) ?_
    exact (mem_closure_iff_frequently.1 (dense_ne 0 x)).mono fun z hz h => hz ((hdet0 z).1 h)
  · simp [gHom]
  · intro a μ
    have hc : HasDerivAt (fun s : ℝ => Real.cosh (α * s)) (α * Real.sinh (α * x 3)) (x 3) := by
      convert ((hasDerivAt_id' (x 3)).const_mul α).cosh using 1; ring
    have hs : HasDerivAt (fun s : ℝ => Real.sinh (α * s)) (α * Real.cosh (α * x 3)) (x 3) := by
      convert ((hasDerivAt_id' (x 3)).const_mul α).sinh using 1; ring
    have hid : ∀ i : Fin 4, DifferentiableAt ℝ (fun z : Point 4 => z i) x := fun i => by fun_prop
    have hcd : DifferentiableAt ℝ (fun z : Point 4 => Real.cosh (α * z 3)) x := by fun_prop
    have hsd : DifferentiableAt ℝ (fun z : Point 4 => Real.sinh (α * z 3)) x := by fun_prop
    have hp : ∀ i : Fin 4, pderiv (fun z : Point 4 => z i) μ x = if μ = i then 1 else 0 :=
      fun i => pderiv_coord i μ x (hasDerivAt_id' (x i))
    fin_cases a
    · change pderiv (fun z : Point 4 => z 0 * Real.cosh (α * z 3)) μ x = _
      rw [pderiv_mul' (hid 0) hcd, hp, pderiv_coord 3 μ x hc]
      fin_cases μ <;> simp [homJac] <;> ring
    · change pderiv (fun z : Point 4 => z 1) μ x = _
      rw [hp]; fin_cases μ <;> simp [homJac]
    · change pderiv (fun z : Point 4 => z 2) μ x = _
      rw [hp]; fin_cases μ <;> simp [homJac]
    · change pderiv (fun z : Point 4 => z 0 * Real.sinh (α * z 3)) μ x = _
      rw [pderiv_mul' (hid 0) hsd, hp, pderiv_coord 3 μ x hs]
      fin_cases μ <;> simp [homJac] <;> ring
  · have h := Real.cosh_sq (α * x 3)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [homJac, minkowskiEinstein, gHom, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_four] <;>
      first
        | ring1
        | linear_combination -h
        | linear_combination α ^ 2 * x 0 ^ 2 * h
  · have h := Real.cosh_sq (α * x 3)
    simp only [homMap, Matrix.cons_val]
    nlinarith [sq_nonneg (x 0)]

/-! ## 3. The bridge (5a) -/

private lemma an_gER {α : ℝ} (hα : 0 < α) (x : Point 4) (μ ν : Fin 4) : ContDiffAt ℝ ⊤ (fun z => gER α z μ ν) x := by
  have hne : x 0 ^ 2 + α ≠ 0 := by positivity
  fin_cases μ <;> fin_cases ν <;> simp [gER, Matrix.diagonal] <;> fun_prop (disch := assumption)

theorem eqBridgeField1935 : EqBridgeField1935 := by
  refine ⟨fun α hα x => ⟨an_gER hα x, ?_, ?_⟩, fun α hα => ⟨?_, ?_⟩⟩
  · have hdet : ∀ z : Point 4, (gER α z).det = -(4 * (z 0 ^ 2 + α) ^ 4 * z 0 ^ 2 * Real.sin (z 1) ^ 2) :=
      fun z => eqEinsteinRosenBridgeMetric.2.2.1 α z hα
    have hiff : ∀ z : Point 4, (gER α z).det ≠ 0 ↔ z 0 ≠ 0 ∧ Real.sin (z 1) ≠ 0 := fun z => by
      have hne : z 0 ^ 2 + α ≠ 0 := by positivity
      rw [hdet]; simp [hne]
    refine star_zero (fun μ ν => (an_gER hα x μ ν).of_le le_top)
      (Eventually.of_forall fun z hz => (eqEinsteinRosenVacuumAndThroat.1 α z ⟨hα, (hiff z).1 hz⟩).1) ?_
    have hop : IsOpen {z : Point 4 | z 0 ≠ 0} := isOpen_ne.preimage (continuous_apply 0)
    exact (mem_closure_iff_frequently.1 ((dense_ne 0).inter_of_isOpen_left dense_sin hop x)).mono
      fun z hz => (hiff z).2 hz
  · intro hx
    refine ⟨by simp [gER, hx], ?_⟩
    rw [eqEinsteinRosenBridgeMetric.2.2.1 α x hα, hx]; ring
  · intro r hr
    have : α / r < 0 := div_neg_of_neg_of_pos hα hr
    linarith
  · intro u₀ hu
    refine ⟨by simp [erRadius, hu], ?_⟩
    have hu0 : u₀ ≠ 0 := by rintro rfl; simp at hu; exact hα.ne hu
    have hnum : Tendsto (fun u : ℝ => |u ^ 2|) (𝓝[≠] u₀) (𝓝 |u₀ ^ 2|) :=
      ((continuous_pow 2).abs.tendsto u₀).mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun u : ℝ => |erRadius α u|) (𝓝[≠] u₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun u : ℝ => |erRadius α u| := by unfold erRadius; fun_prop
        have h := (hc.tendsto u₀).mono_left (nhdsWithin_le_nhds (s := {u₀}ᶜ))
        simpa [erRadius, hu] using h
      · have hne : ∀ᶠ u in 𝓝[≠] u₀, u ≠ -u₀ :=
          nhdsWithin_le_nhds (isOpen_ne.mem_nhds (fun h : u₀ = -u₀ => hu0 (by linarith)))
        filter_upwards [hne, self_mem_nhdsWithin] with u h1 h2
        have hf : erRadius α u = (u - u₀) * (u + u₀) := by unfold erRadius; linear_combination hu
        rw [Set.mem_Ioi, hf]
        exact abs_pos.2 (mul_ne_zero (sub_ne_zero.2 h2) fun h => h1 (by linarith))
    have hfun : (fun u : ℝ => |u ^ 2 / erRadius α u|) = fun u => |u ^ 2| * |erRadius α u|⁻¹ := by
      funext u; rw [abs_div, div_eq_mul_inv]
    rw [hfun]
    exact Tendsto.pos_mul_atTop (abs_pos.2 (pow_ne_zero 2 hu0)) hnum (tendsto_inv_nhdsGT_zero.comp hden)

end Einstein1935.EinsteinRosen
