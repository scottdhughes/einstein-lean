import EinsteinFormal.Hamilton1916.Statements51g
import EinsteinFormal.Hamilton1916.Proofs51e
import EinsteinFormal.Hamilton1916.Proofs51f

/-!
# Proofs of leg 51g: the field equations (7), (8) for the invariants of p. 1113

* `lor_open`: the matrices congruent to diag(−1, −1, −1, 1) are open among the symmetric ones (`lor_near` of leg 51f, moved by the
  congruence).
* `gvar_lor`: for each point of the closure of `Ω` this gives a bound on `ε` and a neighbourhood of the point; the closure is compact, so
  one bound serves for all of `Ω`. That g < 0 at a point does not settle the signature there: the opposite one has it too.
* `eqInvariantAction`: `eqScalarUnique` (i) gives `c` and `d`. For small `ε` it applies to the varied field, so that for `c ≠ 0` the integrand is the
  one of `EqHamiltonCurvature` with `κ = −1/c`, `lam = −d/(2c)`; the two integrals agree near `ε = 0`, and so do their derivatives there.

By `eqScalarUnique` (ii) every pair `c`, `d` occurs.
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (gup sqrtg flatMetric)

/-- The signature of `Lor` gives a negative determinant. -/
private lemma lor_det {G : Matrix (Fin 4) (Fin 4) ℝ} (h : Lor G) : G.det < 0 := by
  obtain ⟨A, hA, h⟩ := h
  have : (diagonal sg).det = -1 := by simp [det_diagonal, Fin.prod_univ_four, sg]
  rw [h, flat0, det_mul, det_mul, det_transpose, this]
  have := mul_self_pos.2 hA; linarith

/-- `Lor` is open among the symmetric matrices. -/
private lemma lor_open {G₀ : Matrix (Fin 4) (Fin 4) ℝ} (h0 : Lor G₀) :
    ∀ᶠ G : Fin 4 → Fin 4 → ℝ in 𝓝 (fun i j => G₀ i j), (∀ i j, G i j = G j i) → Lor (Matrix.of G) := by
  obtain ⟨A, hA, hG⟩ := h0
  have hAB : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA)
  have hBA : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA)
  let Φ : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ := fun G i j => (A⁻¹.transpose * Matrix.of G * A⁻¹) i j
  have hΦ : Continuous Φ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Φ, Matrix.mul_apply, transpose_apply, of_apply]
    fun_prop
  have hΦ0 : Φ (fun i j => G₀ i j) = fun i j => diagonal sg i j := by
    funext i j
    show (A⁻¹.transpose * G₀ * A⁻¹) i j = _
    have e : A⁻¹.transpose * (A.transpose * diagonal sg * A) * A⁻¹ = (A * A⁻¹).transpose * diagonal sg * (A * A⁻¹) := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [hG, flat0, e, hAB, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have h := hΦ.tendsto (fun i j => G₀ i j)
  rw [hΦ0] at h
  refine (h.eventually lor_near).mono fun G hG' hs => ?_
  have hsy : ∀ i j, Φ G i j = Φ G j i := fun i j => by
    have hs' : (Matrix.of G).transpose = Matrix.of G := by ext i j; exact hs j i
    have : (A⁻¹.transpose * Matrix.of G * A⁻¹).transpose = A⁻¹.transpose * Matrix.of G * A⁻¹ := by
      simp only [transpose_mul, transpose_transpose, hs', Matrix.mul_assoc]
    exact congrFun (congrFun this j) i
  obtain ⟨C, hC, hCe⟩ := hG' hsy
  refine ⟨C * A, by rw [det_mul]; exact mul_ne_zero hC hA, ?_⟩
  have e : Matrix.of G = A.transpose * (A⁻¹.transpose * Matrix.of G * A⁻¹) * A := by
    have e1 : A.transpose * A⁻¹.transpose = 1 := by rw [← transpose_mul, hBA, transpose_one]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hBA, mul_one, ← Matrix.mul_assoc, e1, one_mul]
  have e2 : Matrix.of (Φ G) = A⁻¹.transpose * Matrix.of G * A⁻¹ := rfl
  rw [e, ← e2, hCe]; simp only [transpose_mul, Matrix.mul_assoc]

section
variable {g h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U W : Set Pt}

private lemma gup_cd (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) (μ ν : Fin 4) :
    ContDiffAt ℝ 2 (fun z => gup (g z) μ ν) x :=
  jg_gup_contDiffAt (fun a b => (hg.2.1 a b x hx).contDiffAt (hg.1.mem_nhds hx)) (hg.2.2.2 x hx).ne μ ν

/-- The inverse of a varied field with the signature of `Lor` on `W` is a field there. -/
private lemma gvar_fld_lor (hg : Fld 2 g U) (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) {ε : ℝ} (hW : IsOpen W)
    (hWU : W ⊆ U) (hL : ∀ x ∈ W, Lor (gup (g x) + ε • h x)) : Fld 2 (gvar g h ε) W := by
  refine ⟨hW, fun μ ν x hx => ?_, fun x hx μ ν => ?_, fun x hx => ?_⟩
  · exact (Einstein1916.Grundlage.contDiffAt_inv4 (F := fun z => gup (g z) + ε • h z)
      (fun i j => (gup_cd hg (hWU hx) i j).add (contDiffAt_const.mul (hh i j).contDiffAt))
      (lor_det (hL x hx)).ne μ ν).contDiffWithinAt
  · exact Einstein1916.Grundlage.inv_symm _ (lor_symm (hL x hx)) μ ν
  · rw [gvar, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_lt_zero.mpr (lor_det (hL x hx))

end

/-- For small `ε` the varied field is a field on `Ω` with the signature of `Lor` at every point, one bound on `ε` for all of `Ω`. -/
theorem gvar_lor {m : ℕ} {g h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {η : Pt → Fin m → ℝ} {U Ω : Set Pt} (hg : Fld 2 g U)
    (hl : ∀ z ∈ U, Lor (g z)) (hh : VarBd h η Ω) (hO : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : closure Ω ⊆ U) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Fld 2 (gvar g h ε) Ω ∧ ∀ z ∈ Ω, Lor (gvar g h ε z) := by
  have hpt : ∀ y ∈ closure Ω, ∀ᶠ p : ℝ × Pt in 𝓝 ((0 : ℝ), y), Lor (gup (g p.2) + p.1 • h p.2) := by
    intro y hy
    have hyU := hc hy
    let ψ : ℝ × Pt → Fin 4 → Fin 4 → ℝ := fun p i j => gup (g p.2) i j + p.1 * h p.2 i j
    have hψ : ContinuousAt ψ ((0 : ℝ), y) := by
      refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
      exact (ContinuousAt.comp (f := Prod.snd) (g := fun z => gup (g z) i j) (x := ((0 : ℝ), y))
        (gup_cd hg hyU i j).continuousAt continuous_snd.continuousAt).add
        (continuous_fst.continuousAt.mul ((hh.1 i j).continuous.comp continuous_snd).continuousAt)
    have hψ0 : ψ ((0 : ℝ), y) = fun i j => gup (g y) i j := by funext i j; simp [ψ]
    have h1 : ∀ᶠ p : ℝ × Pt in 𝓝 ((0 : ℝ), y), (∀ i j, ψ p i j = ψ p j i) → Lor (Matrix.of (ψ p)) := by
      have := lor_open (lor_gup (hl y hyU))
      rw [← hψ0] at this
      exact hψ.eventually this
    have h2 : ∀ᶠ p : ℝ × Pt in 𝓝 ((0 : ℝ), y), p.2 ∈ U :=
      continuous_snd.continuousAt.eventually (hg.1.mem_nhds hyU)
    filter_upwards [h1, h2] with p hp hpU
    have e : Matrix.of (ψ p) = gup (g p.2) + p.1 • h p.2 := by ext i j; simp [ψ]
    rw [← e]
    refine hp fun i j => ?_
    simp only [ψ]
    rw [Einstein1916.Grundlage.gup_symm (g p.2) (hg.2.2.1 p.2 hpU) i j, hh.2.1 p.2 i j]
  have hev := hb.isCompact_closure.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε y => Lor (gup (g y) + ε • h y)) hpt
  filter_upwards [hev] with ε hε
  have hL : ∀ x ∈ Ω, Lor (gup (g x) + ε • h x) := fun x hx => hε x (subset_closure hx)
  refine ⟨gvar_fld_lor hg hh.1 hO (subset_closure.trans hc) hL, fun x hx => ?_⟩
  have h3 := lor_gup (hL x hx)
  rw [gup_inv' _ (lor_symm (hL x hx))] at h3
  exact h3

theorem eqInvariantAction : EqInvariantAction := by
  intro a r hI
  obtain ⟨c, d, hcd, hd0⟩ := eqScalarUnique.1 a r hI
  refine ⟨c, d, hd0, hcd, fun hc0 m M O g q U Ω hO hM hg hl hq hj hΩ hb hΩU => ?_⟩
  obtain ⟨hC1, hC2⟩ := eqHamiltonCurvature m (-1 / c) (-d / (2 * c)) M O g q U Ω (div_ne_zero (by norm_num) hc0) hO hM hg hq
    hj hΩ hb hΩU
  have k1 : -(1 / (-1 / c)) = c := by field_simp
  have k2 : 2 * (-d / (2 * c)) / (-1 / c) = d := by field_simp
  have hpt : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω → ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Ω,
      sqrtg (gvar g h ε) x * Glin a r (gvar g h ε) x + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)
        = Gdens (-1 / c) (-d / (2 * c)) (gvar g h ε) x
          + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x) := by
    intro h η hv
    filter_upwards [gvar_lor hg hl hv hΩ hb hΩU] with ε ⟨hF, hL⟩ x hx
    rw [hcd _ Ω hF hL x hx, Gdens, k1, k2]; ring
  have hact : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      actionI a r M g q h η Ω =ᶠ[𝓝 0] actionG (-1 / c) (-d / (2 * c)) M g q h η Ω := by
    intro h η hv
    filter_upwards [hpt h η hv] with ε hε
    exact setIntegral_congr_fun hΩ.measurableSet hε
  refine ⟨fun h η hv => ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [(hC1 h η hv).1, hpt h η hv] with ε hi hε
    exact hi.congr_fun (fun x hx => (hε x hx).symm) hΩ.measurableSet
  · exact (hC1 h η hv).2.congr_of_eventuallyEq (hact h η hv)
  · rw [← hC2]
    exact forall₃_congr fun h η hv => by rw [(hact h η hv).deriv_eq]

end Einstein1916.Hamilton
