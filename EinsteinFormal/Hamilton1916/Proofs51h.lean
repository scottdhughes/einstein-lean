import EinsteinFormal.Hamilton1916.Statements51h
import EinsteinFormal.Hamilton1916.Proofs51g

/-!
# Proofs of leg 51h: the variational principle for every invariant of p. 1113, the factor 0 included

* `E7_split`: `𝔊*` for the constants `κ`, `lam` is `1/κ` times the paper's `𝔊*` plus `(2 lam/κ) √−g`, and
  `∂√−g/∂g^{μν} = −½ √−g g_μν` (`jd_sG_line`). So the left side of (7) is `1/κ` times the paper's, plus `(lam/κ) √−g g_μν`.
* `volume_action`: if `G` has a constant value `d` on the varied fields for small `ε`, the integrand is `ℌ* = d √−g + 𝔐`, which
  contains no `g^{μν}_σ`. It is C² where `|g^{μν}| < 0` and `𝔐` is C² (`volM_facts`), so the first variation and (1a) ⟺ (4), (5) are those of leg 51e
  (`region1`, `region_iff`); here the left side of (4) is `½ d √−g g_μν − ∂𝔐/∂g^{μν}`, and that of (5) is that of (8).
* `eqInvariantActionAll`: `eqInvariantAction` gives `c`, `d`. For `c ≠ 0` it also gives the field equations with `κ = −1/c`,
  `lam = −d/(2c)`, and `E7_split` turns their left side into `−c E7 + ½ d √−g g_μν`. For `c = 0`, `G = d` on the varied fields for
  small `ε` (`gvar_lor`), and `volume_action` applies.
* `volume_vacuum`: `√−g g_μν` is not 0 for all `μ`, `ν`, since g ≠ 0.
* `glin_const`: the coefficients 0 and the rest `d` give the invariant `G = d`.
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd pd_const)
open Einstein1916.Grundlage (gup sqrtg)
open Einstein1918.Energiesatz (sG GsG gupd)

/-- `Σ B_ji (symE μ ν)_ij = B_μν` for a symmetric `B`. -/
private lemma sum_symE (B : Matrix (Fin 4) (Fin 4) ℝ) (hB : ∀ i j, B i j = B j i) (μ ν : Fin 4) :
    ∑ i, ∑ j, B j i * symE μ ν i j = B μ ν := by
  simp [symE, mul_add, ite_and, Finset.sum_add_distrib]
  rw [hB ν μ]
  ring

section Field

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}

/-- `∂√−g/∂g^{μν} = −½ √−g g_μν` at a point of a field. -/
private lemma sG_line (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) (μ ν : Fin 4) :
    HasDerivAt (fun ε : ℝ => sG (gup (g x) + ε • symE μ ν)) (-1 / 2 * (sqrtg g x * g x μ ν)) 0 := by
  have hs := hg.2.2.1 x hx
  have hi : (gup (g x))⁻¹ = g x := by
    rw [gup_inv' _ hs]
    exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 (hg.2.2.2 x hx).ne)
  have e : sG (gup (g x)) = sqrtg g x := by rw [sG, hi]; rfl
  have h := jd_sG_line (gup (g x)) (symE μ ν) (jg_det_gup_neg (hg.2.2.2 x hx))
  rw [hi, sum_symE _ hs, e] at h
  convert h using 1
  ring

/-- The left side of (7) for `𝔊*` with the constants `κ`, `lam` is `1/κ` times that of the paper's `𝔊*` (`κ = 1`, `lam = 0`), plus
`(lam/κ) √−g g_μν`, at every point of a field. Nothing is supposed of `κ`: for `κ = 0` both sides are 0, with `1/0 = 0`. -/
theorem E7_split (κ lam : ℝ) (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) (μ ν : Fin 4) :
    E7 κ lam g μ ν x = 1 / κ * E7 1 0 g μ ν x + lam / κ * (sqrtg g x * g x μ ν) := by
  have hD : ∀ α, (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν α) =
      (1 / κ) • fun z => dFd (GsG 1 0) (gup (g z)) (gupd g z) μ ν α := by
    intro α
    funext z
    have e : (fun ε : ℝ => GsG κ lam (gup (g z)) (gupd g z + ε • symE3 α μ ν)) =
        fun ε => 1 / κ * GsG 1 0 (gup (g z)) (gupd g z + ε • symE3 α μ ν) + 2 * lam / κ * sG (gup (g z)) := by
      funext ε
      simp only [GsG]
      ring
    rw [Pi.smul_apply, smul_eq_mul, dFd, dFd, e, deriv_add_const, deriv_const_mul_field]
  have hG : dFg (GsG κ lam) (gup (g x)) (gupd g x) μ ν =
      1 / κ * dFg (GsG 1 0) (gup (g x)) (gupd g x) μ ν + 2 * lam / κ * (-1 / 2 * (sqrtg g x * g x μ ν)) := by
    have e : (fun ε : ℝ => GsG κ lam (gup (g x) + ε • symE μ ν) (gupd g x)) =
        fun ε => 1 / κ * GsG 1 0 (gup (g x) + ε • symE μ ν) (gupd g x) + 2 * lam / κ * sG (gup (g x) + ε • symE μ ν) := by
      funext ε
      simp only [GsG]
      ring
    have h1 : DifferentiableAt ℝ (fun ε : ℝ => GsG 1 0 (gup (g x) + ε • symE μ ν) (gupd g x)) 0 := by
      simpa only [smul_zero, add_zero] using (hasDerivAt_GsG_line 1 0 (gup (g x)) (symE μ ν) (gupd g x) 0
        (jg_det_gup_neg (hg.2.2.2 x hx)) (symE_symm μ ν) fun _ _ _ => rfl).differentiableAt
    rw [dFg, e]
    exact ((h1.hasDerivAt.const_mul _).add ((sG_line hg hx μ ν).const_mul _)).deriv
  have hp : ∀ α, pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν α) α x =
      1 / κ * pd (fun z => dFd (GsG 1 0) (gup (g z)) (gupd g z) μ ν α) α x := by
    intro α
    rw [hD α, pd, fderiv_const_smul_field]
    rfl
  simp only [E7, hp, hG, ← Finset.mul_sum]
  ring

end Field

/-! ## A constant invariant: `ℌ* = d √−g + 𝔐` -/

section Volume

variable {m : ℕ} {M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ} {O : Set (JetM m)}
  {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {q : Pt → Fin m → ℝ} {U Ω : Set Pt}

/-- `ℌ* = d √−g + 𝔐`, as a function of the `g^{μν}`, `g^{μν}_σ`, `q_(ϱ)`, `q_(ϱ)α`; the `g^{μν}_σ` do not occur. -/
private noncomputable def volM (d : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ :=
  fun G _ q dq => d * sG G + M G q dq

/-- `ℌ* = d √−g + 𝔐`: C² on an open set that contains the arguments given by the fields, and its `E4`, `E5`. -/
private lemma volM_facts (d : ℝ) (hO : IsOpen O) (hM : ContDiffOn ℝ 2 (ofJetM M) O) (hg : Fld 2 g U)
    (hj : ∀ x ∈ U, jetM g q x ∈ O) :
    ∃ O' : Set (JetH m), IsOpen O' ∧ ContDiffOn ℝ 2 (ofJetH (volM d M)) O' ∧ (∀ x ∈ U, jetH g q x ∈ O') ∧
      (∀ x ∈ U, ∀ μ ν, E4 (volM d M) g q μ ν x = d / 2 * (sqrtg g x * g x μ ν) - dMg M g q μ ν x) ∧
      ∀ x i, E5 (volM d M) g q i x = E8 M g q i x := by
  let π : JetH m → JetM m := fun p => (p.1, p.2.2.1, p.2.2.2)
  have hπ : ContDiff ℝ 2 π := by fun_prop
  let O' : Set (JetH m) := {p | (Matrix.of p.1).det < 0} ∩ π ⁻¹' O
  have hO' : IsOpen O' :=
    (isOpen_lt (Continuous.matrix_det continuous_fst) continuous_const).inter (hO.preimage hπ.continuous)
  have hH : ContDiffOn ℝ 2 (ofJetH (volM d M)) O' := by
    have h1 : ContDiffOn ℝ 2 (fun p : JetH m => d * sG (Matrix.of p.1)) O' := fun p hp => by
      have hp' : (Matrix.of p.1).det < 0 := hp.1
      have hdet : ContDiffAt ℝ 2 (fun p : JetH m => (Matrix.of p.1).det) p := by
        simp only [Matrix.det_apply', Matrix.of_apply]
        exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => by fun_prop)
      have hs : ContDiffAt ℝ 2 (fun p : JetH m => sG (Matrix.of p.1)) p := by
        simp only [sG, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact (hdet.inv hp'.ne).neg.sqrt (neg_ne_zero.mpr (inv_ne_zero hp'.ne))
      exact (contDiffAt_const.mul hs).contDiffWithinAt
    exact h1.add (hM.comp hπ.contDiffOn fun p hp => hp.2)
  have hj' : ∀ x ∈ U, jetH g q x ∈ O' := fun x hx => by
    refine ⟨?_, hj x hx⟩
    rw [Set.mem_ofPred_eq]
    simp only [jetH, jd_of_eta]
    exact jg_det_gup_neg (hg.2.2.2 x hx)
  have h4 : ∀ x ∈ U, ∀ μ ν, E4 (volM d M) g q μ ν x = d / 2 * (sqrtg g x * g x μ ν) - dMg M g q μ ν x := by
    intro x hx μ ν
    have hD : ∀ α, (fun z => dFd (fun G D => volM d M G D (q z) (jetQ q z)) (gup (g z)) (gupd g z) μ ν α) = fun _ => 0 :=
      fun α => funext fun z => deriv_const _ _
    have hMd : DifferentiableAt ℝ (fun ε : ℝ => M (gup (g x) + ε • symE μ ν) (q x) (jetQ q x)) 0 := by
      have hd : DifferentiableAt ℝ (ofJetM M) (jetM g q x) :=
        ((hM _ (hj x hx)).contDiffAt (hO.mem_nhds (hj x hx))).differentiableAt (by norm_num)
      have hl : DifferentiableAt ℝ (fun ε : ℝ => jetM g q x + ε • ((fun a b => symE μ ν a b, 0, 0) : JetM m)) 0 := by
        fun_prop
      have hc := DifferentiableAt.comp (0 : ℝ) (f := fun ε : ℝ => jetM g q x + ε • ((fun a b => symE μ ν a b, 0, 0) : JetM m))
        (g := ofJetM M) (by simpa using hd) hl
      refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)
      simp only [Function.comp_apply, ofJetM, jetM, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
      rfl
    have hG : dFg (fun G D => volM d M G D (q x) (jetQ q x)) (gup (g x)) (gupd g x) μ ν =
        d * (-1 / 2 * (sqrtg g x * g x μ ν)) + dMg M g q μ ν x :=
      (((sG_line hg hx μ ν).const_mul d).add hMd.hasDerivAt).deriv
    unfold E4
    simp only [hD, hG, pd_const, Finset.sum_const_zero]
    ring
  have h5 : ∀ x i, E5 (volM d M) g q i x = E8 M g q i x := by
    intro x i
    have hD : ∀ z α, dLdq (volM d M (gup (g z)) (gupd g z)) (q z) (jetQ q z) i α =
        dLdq (M (gup (g z))) (q z) (jetQ q z) i α := fun z α => deriv_const_add _
    have hG : dLq (volM d M (gup (g x)) (gupd g x)) (q x) (jetQ q x) i =
        dLq (M (gup (g x))) (q x) (jetQ q x) i := deriv_const_add _
    unfold E5 E8
    simp only [hD, hG]
  exact ⟨O', hO', hH, hj', h4, h5⟩

/-- If `G = Glin a r` has the constant value `d` on the varied fields for small `ε`, then `∫_Ω (√−g G + 𝔐) dτ` exists for small
`ε`, has at `ε = 0` the derivative `−∫_Ω (Σ (½ d √−g g_μν − ∂𝔐/∂g^{μν}) h^{μν} + Σ E8 η_ϱ)`, and this vanishes for all variations
of p. 1112 if and only if `½ d √−g g_μν = ∂𝔐/∂g^{μν}` and (8) hold in `Ω`. -/
private lemma volume_action {a : Matrix (Fin 4) (Fin 4) ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {r : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ} {d : ℝ} (hO : IsOpen O)
    (hM : ContDiffOn ℝ 2 (ofJetM M) O) (hg : Fld 2 g U) (hq : ContDiffOn ℝ 2 q U) (hj : ∀ x ∈ U, jetM g q x ∈ O)
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U)
    (hd : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Ω, Glin a r (gvar g h ε) x = d) :
    (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      (∀ᶠ ε in 𝓝 (0 : ℝ), IntegrableOn (fun x => sqrtg (gvar g h ε) x * Glin a r (gvar g h ε) x
        + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)) Ω) ∧
      HasDerivAt (actionI a r M g q h η Ω)
        (-∫ x in Ω, (∑ μ, ∑ ν, (d / 2 * (sqrtg g x * g x μ ν) - dMg M g q μ ν x) * h x μ ν
          + ∑ i, E8 M g q i x * η x i)) 0) ∧
    ((∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
        deriv (actionI a r M g q h η Ω) 0 = 0) ↔
      (∀ x ∈ Ω, ∀ μ ν, d / 2 * (sqrtg g x * g x μ ν) = dMg M g q μ ν x) ∧ (∀ x ∈ Ω, ∀ i, E8 M g q i x = 0)) := by
  obtain ⟨O', hO', hH, hj', h4, h5⟩ := volM_facts d hO hM hg hj
  have hsub : Ω ⊆ U := subset_closure.trans hΩU
  have hpt : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω → ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Ω,
      sqrtg (gvar g h ε) x * Glin a r (gvar g h ε) x + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)
        = volM d M (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x) := by
    intro h η hv
    filter_upwards [hd h η hv] with ε hε x hx
    rw [hε x hx, mul_comm (sqrtg (gvar g h ε) x) d]
    rfl
  have hact : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      actionI a r M g q h η Ω =ᶠ[𝓝 0] action1 (volM d M) g q h η Ω := by
    intro h η hv
    filter_upwards [hpt h η hv] with ε hε
    exact setIntegral_congr_fun hΩ.measurableSet hε
  refine ⟨fun h η hv => ?_, ?_⟩
  · obtain ⟨hi, hk⟩ := region1 hO' hH hg hq hj' hΩ hb hΩU hv
    have he : ∫ x in Ω, (∑ μ, ∑ ν, E4 (volM d M) g q μ ν x * h x μ ν + ∑ i, E5 (volM d M) g q i x * η x i) =
        ∫ x in Ω, (∑ μ, ∑ ν, (d / 2 * (sqrtg g x * g x μ ν) - dMg M g q μ ν x) * h x μ ν + ∑ i, E8 M g q i x * η x i) :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx => by simp only [h4 x (hsub hx), h5]
    rw [he] at hk
    refine ⟨?_, hk.congr_of_eventuallyEq (hact h η hv)⟩
    filter_upwards [hi, hpt h η hv] with ε hi hε
    exact hi.congr_fun (fun x hx => (hε x hx).symm) hΩ.measurableSet
  · have h6 : (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
          deriv (actionI a r M g q h η Ω) 0 = 0) ↔
        ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
          deriv (action1 (volM d M) g q h η Ω) 0 = 0 :=
      forall₃_congr fun h η hv => by rw [(hact h η hv).deriv_eq]
    rw [h6, region_iff hO' hH hg hq hj' hΩ hb hΩU]
    refine and_congr (forall₂_congr fun x hx => forall₂_congr fun μ ν => ?_)
      (forall₂_congr fun x _ => forall_congr' fun i => by rw [h5])
    rw [h4 x (hsub hx), sub_eq_zero]

end Volume

/-! ## Every factor -/

/-- (1), (6), (7), (8) for every invariant of p. 1113, the factor `c = 0` included. -/
theorem eqInvariantActionAll : EqInvariantActionAll := by
  intro a r hI
  obtain ⟨c, d, hd0, hcd, hne⟩ := eqInvariantAction a r hI
  refine ⟨c, d, hd0, hcd, fun m M O g q U Ω hO hM hg hl hq hj hΩ hb hΩU => ?_⟩
  by_cases hc : c = 0
  · subst hc
    have hd : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
        ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Ω, Glin a r (gvar g h ε) x = d := by
      intro h η hv
      filter_upwards [gvar_lor hg hl hv hΩ hb hΩU] with ε ⟨hF, hL⟩ x hx
      rw [hcd _ Ω hF hL x hx, zero_mul, zero_add]
    simpa only [neg_zero, zero_mul, zero_add] using volume_action hO hM hg hq hj hΩ hb hΩU hd
  · obtain ⟨h1, h2⟩ := hne hc m M O g q U Ω hO hM hg hl hq hj hΩ hb hΩU
    have k : ∀ x ∈ Ω, ∀ μ ν,
        E7 (-1 / c) (-d / (2 * c)) g μ ν x = -c * E7 1 0 g μ ν x + d / 2 * (sqrtg g x * g x μ ν) := by
      intro x hx μ ν
      have k1 : 1 / (-1 / c) = -c := by field_simp
      have k2 : -d / (2 * c) / (-1 / c) = d / 2 := by field_simp
      rw [E7_split _ _ hg (hΩU (subset_closure hx)), k1, k2]
    refine ⟨fun h η hv => ⟨(h1 h η hv).1, ?_⟩, ?_⟩
    · have he : ∫ x in Ω, (∑ μ, ∑ ν, (E7 (-1 / c) (-d / (2 * c)) g μ ν x - dMg M g q μ ν x) * h x μ ν
            + ∑ i, E8 M g q i x * η x i) =
          ∫ x in Ω, (∑ μ, ∑ ν, (-c * E7 1 0 g μ ν x + d / 2 * (sqrtg g x * g x μ ν) - dMg M g q μ ν x) * h x μ ν
            + ∑ i, E8 M g q i x * η x i) :=
        setIntegral_congr_fun hΩ.measurableSet fun x hx => by simp only [k x hx]
      rw [← he]
      exact (h1 h η hv).2
    · rw [h2]
      exact and_congr_left' (forall₂_congr fun x hx => forall₂_congr fun μ ν => by rw [k x hx])

/-! ## The case `c = 0` -/

/-- The case `c = 0`, `d ≠ 0` without matter (`𝔐 = 0`). The equations `½ d √−g g_μν = 0`, for all `μ`, `ν`, hold at no point of a
field, since g ≠ 0. So if `G = Glin a r` has the constant value `d` for the fields of the signature of diag(−1, −1, −1, 1), then
for such a field and a non-empty `Ω` the derivative of `∫_Ω √−g G dτ` at `ε = 0` does not vanish for all variations of p. 1112. -/
theorem volume_vacuum {d : ℝ} (hd : d ≠ 0) :
    (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U →
      ∀ x ∈ U, ¬ ∀ μ ν, d / 2 * (sqrtg g x * g x μ ν) = 0) ∧
    ∀ (a : Matrix (Fin 4) (Fin 4) ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (r : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ),
      (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U → (∀ z ∈ U, Lor (g z)) → ∀ x ∈ U, Glin a r g x = d) →
      ∀ (m : ℕ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (U Ω : Set Pt), Fld 2 g U → (∀ z ∈ U, Lor (g z)) →
        ContDiffOn ℝ 2 q U → IsOpen Ω → Bornology.IsBounded Ω → closure Ω ⊆ U → Ω.Nonempty →
        ¬ ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
          deriv (actionI a r (fun _ _ _ => 0) g q h η Ω) 0 = 0 := by
  have p1 : ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U →
      ∀ x ∈ U, ¬ ∀ μ ν, d / 2 * (sqrtg g x * g x μ ν) = 0 := by
    intro g U hg x hx h0
    have hdet := hg.2.2.2 x hx
    have hs : sqrtg g x ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hdet)).ne'
    have hz : g x = 0 := by
      ext μ ν
      simpa [hd, hs] using h0 μ ν
    rw [hz, det_zero] at hdet
    exact lt_irrefl _ hdet
  refine ⟨p1, fun a r hG m g q U Ω hg hl hq hΩ hb hΩU ⟨x, hx⟩ hst => ?_⟩
  have hev : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Ω, Glin a r (gvar g h ε) x = d := by
    intro h η hv
    filter_upwards [gvar_lor hg hl hv hΩ hb hΩU] with ε ⟨hF, hL⟩ x hx
    exact hG _ Ω hF hL x hx
  have hM : ContDiffOn ℝ 2 (ofJetM (m := m) fun _ _ _ => 0) Set.univ := contDiffOn_const
  have h := ((volume_action isOpen_univ hM hg hq (fun _ _ => Set.mem_univ _) hΩ hb hΩU hev).2.1 hst).1 x hx
  refine p1 g U hg x (hΩU (subset_closure hx)) fun μ ν => ?_
  rw [h μ ν]
  simp [dMg, dFg]

/-- For every `d` the constant `G = d` is an invariant of the form of p. 1113 (the proof takes the coefficients 0 and the rest `d`), and
by `EqScalarUnique` (iii) its constants are `0` and `d`: the case `c = 0` of `EqInvariantActionAll` occurs. -/
theorem glin_const (d : ℝ) :
    ∃ (a : Matrix (Fin 4) (Fin 4) ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (r : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ),
      InvOn Lor a r ∧ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), Glin a r g x = d := by
  have h : ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), Glin (fun _ _ _ _ _ => 0) (fun _ _ => d) g x = d :=
    fun g x => by simp [Glin]
  exact ⟨_, _, fun U V g φ _ _ _ _ _ _ y _ => by rw [h, h], h⟩

end Einstein1916.Hamilton
