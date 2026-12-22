import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Kosmologie1917.Statements48
import EinsteinFormal.Grundlage1916.Proofs38

/-!
# Proofs for *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), §§ 1–2, leg 48

The eight Props of `Statements48.lean`; the body below is that file's, verbatim. Lemmas of earlier legs are opened by
name: leg 8's `pd_radial`, `radial_div`, `xs`, `rr_sq`, `continuous_rr`, `pl`; leg 37's `lap3_congr`, `pd2_affine`,
`pd2_q`, `lap3_inside`; leg 38's `rr_pl_axis` (`EinsteinFormal.Grundlage1916.Proofs38` imports them all).

* The radial Laplacian: ∂f(r)/∂x_σ = x_σ f′(r)/r near the point (leg 8's `pd_radial`), and the divergence of
  x_σ F(r) is 3F + rF′ (leg 8's `radial_div`) with F = f′/r, so Δf(r) = f″ + 2f′/r (`lap3_radial`,
  `lap3_radial_of`); for r^q, Δ = q(q + 1) r^{q−2} (`lap3_rpow`), so `radSol` solves (1) for p ≠ 2, 3 (`radSol_eq`,
  `eq1_ii`), and 4πKc log r and 4πKc log log r solve it for their densities (`eq1_iii`, `eq1_loglog`); the limits by
  `tendsto_rpow_atTop`, `tendsto_rpow_neg_atTop` and `Real.tendsto_log_atTop` (`eq1_lim`, `eq1_log_lim`,
  `eq1_loglog_lim`); the density of the control is positive for r > e and its ρ r² → 0 (`eq1_loglog_rho`).
* The necessity (`eq1_vi`): on the axis (r, 0, 0, 0) (leg 38's `rr_pl_axis`) (1) is f″ + 2f′/r = 4πKρ(r) for
  r ≥ r₀, so (r²f′)′ = 4πK r²ρ ≥ 4πKc; with k = 4πKc, H(s) = s²f′(s) − ks is monotone on [r₀, ∞)
  (`monotoneOn_of_deriv_nonneg`), so f′(s) ≥ k/s − D/s² with D = kr₀ − r₀²f′(r₀), and G(s) = f(s) − k log s + D/s is
  monotone too; f ≥ k log s − D/s + G(r₀) → +∞. The C² hypothesis gives f′ and f″ on r > 0 through
  `contDiffOn_succ_iff_deriv_of_isOpen`.
* The mass (`eqMass143`): s²·s^{−p} = s^{2−p} (`integrand_eq`) and the shell integral by `integral_rpow`
  (`shell_int`), 4πc (R^{3−p} − 1)/(3 − p) → +∞ for p < 3; Gauss's law by differentiating `radSol`
  (`Real.hasDerivAt_rpow_const`) against `shell_int` from 0, which is 4πc r^{3−p}/(3 − p) for p < 3.
* Boltzmann (`eqBoltz143`): the limit by continuity of exp, the ratio positive by `Real.exp_pos`, ρ_c = 0 by the
  uniqueness of limits along a nontrivial filter (`tendsto_nhds_unique`), the centre by exp 0 = 1.
* (2), (3) (`eq3`): Δ of a constant is 0 (`lap3_const`, `lap3_add_const`), λ phi3 = −4πKρ₀ (`lam_phi3`), Δ(kr²) = 6k
  (`lap3_quad`, by leg 37's `pd2_affine`, `pd2_q`); the point field −KM e^{−μr}/r through `lap3_radial_of`, and
  1 − μr ≤ e^{−μr} ≤ 1 (`Real.add_one_le_exp`) for the bound (`yukawa`); the force of a constant by leg 1's
  `pd_const`.
* (4), (5) (`eq4`): det diag(−a, −a, −a, b) = −a³b (`det_gIso`), so √−g = √(a³b) (`sqrtg_gIso`); (5) and (4) for
  the diagonal field (`ds5_gIso`, `P4_gIso`); the components of `uIso` and their ε-derivative at 0 by `HasDerivAt`
  of the root √(b − aε²|w|²); at rest by `uIso_zero`.
* The inertia (`eqInert145`): m A/√B = m A²√A where A³B = 1 (`inert_eq`); A → 0 from m A²√A → 0 through the power
  5/2 and its inverse (`sq_sqrt_rpow`, `Real.rpow_rpow_inv`, `Real.continuousAt_rpow_const`), B = A⁻³ → +∞
  (`Filter.Tendsto.inv_tendsto_nhdsGT_zero`), m√B → +∞ (`Real.tendsto_sqrt_atTop`); the limit at (1, 1) by
  continuity.
* The second (5) (`eq5b`): leg 35's `T58` with p = 0, unfolded; the ratio componentwise from `uIso`.
* The array (`eqArray147`): leg 25's `flatMetric` is diag(−1, −1, −1, 1) = `gIso` with A = B = 1 (`flat_eq_gIso`),
  so √−g = 1 by `sqrtg_gIso`, and the components by `P4_gIso` with `uIso` at a = b = 1 and `uIso_zero`.
* Further lemmas: M(s) = s²f′(s) is nondecreasing and f(b) − f(a) lies between M(a)(1/a − 1/b) and M(b)(1/a − 1/b)
  (`radial_diff_bounds`), so for a density nonnegative and nonincreasing on r ≥ r₀ a finite limit of f forces ρ r² → 0
  (`eq1_monotone_necessity`, through M(r) − M(r/2) ≥ 4πK (7/24) ρ(r) r³); `EqInert145` (ii) met on ℕ
  (`inert145_witness`); `Eq5b` (ii) as a ratio and its large-v control (`eq5b_ratio`, `eq5b_large_v`); the energy at
  least the rest energy (`energy_ge_rest`); the p. 147 field with inertia 32m at the centre (`inertia147_interior`);
  spatial infinity a nontrivial filter and the Boltzmann control (`spatialInf_neBot`, `boltz_needs_limit`).
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt pd pd2 pd_eq_of_eventuallyEq pd_const)
open Einstein1915.Nov18 (rr rr_sq continuous_rr pd_radial radial_div xs pd_xs_self pl)
open Einstein1916.Grundlage (lap3 sqrtg flatMetric T58 gup lap3_congr pd2_affine pd2_q lap3_inside rr_pl_axis)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1917.Kosmologie

/-! ## The radial Laplacian -/

/-- Δ f(r) = f″(r) + 2f′(r)/r at a point with r ≠ 0. -/
theorem lap3_radial (f : ℝ → ℝ) (x : Pt) (hx : rr x ≠ 0) (hf : ∀ᶠ s in 𝓝 (rr x), DifferentiableAt ℝ f s)
    (hf' : DifferentiableAt ℝ (deriv f) (rr x)) :
    lap3 (fun z => f (rr z)) x = deriv (deriv f) (rr x) + 2 * deriv f (rr x) / rr x := by
  have hcont : ContinuousAt rr x := continuous_rr.continuousAt
  have hne : ∀ᶠ z in 𝓝 x, rr z ≠ 0 := hcont.eventually_ne hx
  have hdf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f (rr z) := hcont.eventually hf
  let F : ℝ → ℝ := fun s => deriv f s / s
  have hpd : ∀ σ : Fin 4, pd (fun z => f (rr z)) σ =ᶠ[𝓝 x] fun z => xs z σ * F (rr z) := fun σ => by
    filter_upwards [hne, hdf] with z hz hfz
    rw [pd_radial f z hz hfz σ]
    simp only [F]; field_simp
  have hF : HasDerivAt F ((deriv (deriv f) (rr x) * rr x - deriv f (rr x)) / rr x ^ 2) (rr x) := by
    have := hf'.hasDerivAt.div (hasDerivAt_id' (rr x)) hx
    convert this using 1; ring
  have hsum := radial_div F x hx hF.differentiableAt
  rw [hF.deriv] at hsum
  have h3 : pd (fun y => xs y 3 * F (rr y)) 3 x = 0 := by
    have : (fun y => xs y 3 * F (rr y)) = fun _ => 0 := funext fun y => by simp [xs]
    rw [this, pd_const]
  simp only [Fin.sum_univ_four, h3, add_zero] at hsum
  have e : ∀ σ : Fin 4, pd2 (fun z => f (rr z)) σ σ x = pd (fun y => xs y σ * F (rr y)) σ x := fun σ =>
    pd_eq_of_eventuallyEq (hpd σ) σ
  simp only [lap3, e, hsum]
  simp only [F]
  field_simp
  ring

/-- The radial Laplacian with explicit derivatives: f has the derivative f₁ near r and f₁ the derivative f₂ at r. -/
theorem lap3_radial_of (f f₁ : ℝ → ℝ) (f₂ : ℝ) (x : Pt) (hx : rr x ≠ 0)
    (h1 : ∀ᶠ s in 𝓝 (rr x), HasDerivAt f (f₁ s) s) (h2 : HasDerivAt f₁ f₂ (rr x)) :
    lap3 (fun z => f (rr z)) x = f₂ + 2 * f₁ (rr x) / rr x := by
  have hd : deriv f =ᶠ[𝓝 (rr x)] f₁ := h1.mono fun s hs => hs.deriv
  have hd2 : HasDerivAt (deriv f) f₂ (rr x) := h2.congr_of_eventuallyEq hd
  rw [lap3_radial f x hx (h1.mono fun s hs => hs.differentiableAt) hd2.differentiableAt, hd2.deriv,
    hd.eq_of_nhds]

theorem rr_pos {x : Pt} (hx : rr x ≠ 0) : 0 < rr x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)

theorem ev_pos {r : ℝ} (hr : 0 < r) : ∀ᶠ s in 𝓝 r, 0 < s := lt_mem_nhds hr

/-- Δ (C r^q) = C q (q + 1) r^{q−2} off the centre. -/
theorem lap3_rpow (C q : ℝ) (x : Pt) (hx : rr x ≠ 0) :
    lap3 (fun z => C * rr z ^ q) x = C * q * (q + 1) * rr x ^ (q - 2) := by
  have hr := rr_pos hx
  have h1 : ∀ᶠ s in 𝓝 (rr x), HasDerivAt (fun s => C * s ^ q) (C * (q * s ^ (q - 1))) s :=
    (ev_pos hr).mono fun s hs => (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul C
  have h2 : HasDerivAt (fun s => C * (q * s ^ (q - 1))) (C * (q * ((q - 1) * rr x ^ (q - 1 - 1)))) (rr x) :=
    ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul q).const_mul C
  rw [lap3_radial_of _ _ _ x hx h1 h2]
  have e1 : rr x ^ (q - 1 - 1) = rr x ^ (q - 2) := by ring_nf
  have e2 : rr x ^ (q - 1) = rr x ^ (q - 2) * rr x := by
    rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
  rw [e1, e2]
  field_simp
  ring

theorem radSol_eq (K c p : ℝ) : radSol K c p = fun r => 4 * Real.pi * K * c / ((2 - p) * (3 - p)) * r ^ (2 - p) := by
  funext r; simp only [radSol]; ring

theorem eq1_ii (K c p : ℝ) (x : Pt) (h2 : p ≠ 2) (h3 : p ≠ 3) (hx : rr x ≠ 0) :
    lap3 (fun z => radSol K c p (rr z)) x = 4 * Real.pi * K * (c * rr x ^ (-p)) := by
  rw [radSol_eq, lap3_rpow _ _ x hx]
  have a2 : (2 - p) ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  have a3 : (3 - p) ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  rw [show 2 - p - 2 = -p by ring, show 2 - p + 1 = 3 - p by ring]
  field_simp

theorem eq1_iii (K c : ℝ) (x : Pt) (hx : rr x ≠ 0) :
    lap3 (fun z => 4 * Real.pi * K * c * Real.log (rr z)) x = 4 * Real.pi * K * (c / rr x ^ 2) := by
  have hr := rr_pos hx
  set A := 4 * Real.pi * K * c
  have h1 : ∀ᶠ s in 𝓝 (rr x), HasDerivAt (fun s => A * Real.log s) (A * s⁻¹) s :=
    (ev_pos hr).mono fun s hs => (Real.hasDerivAt_log hs.ne').const_mul A
  have h2 : HasDerivAt (fun s => A * s⁻¹) (A * (-(rr x ^ 2)⁻¹)) (rr x) :=
    (hasDerivAt_inv hr.ne').const_mul A
  rw [lap3_radial_of _ _ _ x hx h1 h2]
  simp only [A]
  field_simp
  ring

theorem eq1_lim (K c p : ℝ) (hKc : 0 < K * c) :
    (2 < p → p ≠ 3 → Tendsto (radSol K c p) atTop (𝓝 0)) ∧ (p < 2 → Tendsto (radSol K c p) atTop atTop) := by
  have hpi := Real.pi_pos
  refine ⟨fun hp h3 => ?_, fun hp => ?_⟩
  · rw [radSol_eq]
    have h := (tendsto_rpow_neg_atTop (show 0 < p - 2 by linarith)).const_mul
      (4 * Real.pi * K * c / ((2 - p) * (3 - p)))
    rw [mul_zero] at h
    refine h.congr fun r => ?_
    rw [neg_sub]
  · rw [radSol_eq]
    have hC : 0 < 4 * Real.pi * K * c / ((2 - p) * (3 - p)) := by
      apply div_pos
      · have : 0 < 4 * Real.pi * (K * c) := by positivity
        linarith [show 4 * Real.pi * K * c = 4 * Real.pi * (K * c) by ring]
      · apply mul_pos <;> linarith
    exact (tendsto_rpow_atTop (show 0 < 2 - p by linarith)).const_mul_atTop hC

theorem eq1_log_lim (K c : ℝ) (hKc : 0 < K * c) :
    Tendsto (fun r => 4 * Real.pi * K * c * Real.log r) atTop atTop := by
  have hA : 0 < 4 * Real.pi * K * c := by
    have := Real.pi_pos; nlinarith [show 4 * Real.pi * K * c = 4 * Real.pi * (K * c) by ring]
  exact Real.tendsto_log_atTop.const_mul_atTop hA

theorem eq1_loglog_lim (K c : ℝ) (hKc : 0 < K * c) :
    Tendsto (fun r => 4 * Real.pi * K * c * Real.log (Real.log r)) atTop atTop := by
  have hA : 0 < 4 * Real.pi * K * c := by
    have := Real.pi_pos; nlinarith [show 4 * Real.pi * K * c = 4 * Real.pi * (K * c) by ring]
  exact (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hA

theorem eq1_loglog (K c : ℝ) (x : Pt) (hx : 1 < rr x) :
    lap3 (fun z => 4 * Real.pi * K * c * Real.log (Real.log (rr z))) x
      = 4 * Real.pi * K * (c * (1 / Real.log (rr x) - 1 / Real.log (rr x) ^ 2) / rr x ^ 2) := by
  have hr : 0 < rr x := by linarith
  have hL : 0 < Real.log (rr x) := Real.log_pos hx
  set A := 4 * Real.pi * K * c
  have h1 : ∀ᶠ s in 𝓝 (rr x), HasDerivAt (fun s => A * Real.log (Real.log s)) (A * (s⁻¹ / Real.log s)) s :=
    (lt_mem_nhds hx).mono fun s hs =>
      ((Real.hasDerivAt_log (by linarith : s ≠ 0)).log (Real.log_pos hs).ne').const_mul A
  have h2 : HasDerivAt (fun s => A * (s⁻¹ / Real.log s))
      (A * ((-(rr x ^ 2)⁻¹ * Real.log (rr x) - (rr x)⁻¹ * (rr x)⁻¹) / Real.log (rr x) ^ 2)) (rr x) :=
    ((hasDerivAt_inv hr.ne').div (Real.hasDerivAt_log hr.ne') hL.ne').const_mul A
  rw [lap3_radial_of _ _ _ x (by linarith) h1 h2]
  simp only [A]
  field_simp
  ring

theorem eq1_loglog_rho (c : ℝ) (hc : 0 < c) :
    (∀ r, Real.exp 1 < r → 0 < c * (1 / Real.log r - 1 / Real.log r ^ 2) / r ^ 2)
    ∧ Tendsto (fun r => c * (1 / Real.log r - 1 / Real.log r ^ 2) / r ^ 2 * r ^ 2) atTop (𝓝 0) := by
  refine ⟨fun r hr => ?_, ?_⟩
  · have hr0 : 0 < r := lt_trans (Real.exp_pos 1) hr
    have hL : 1 < Real.log r := by rw [Real.lt_log_iff_exp_lt hr0]; exact hr
    have : 0 < 1 / Real.log r - 1 / Real.log r ^ 2 := by
      rw [show 1 / Real.log r - 1 / Real.log r ^ 2 = (Real.log r - 1) / Real.log r ^ 2 by
        field_simp]
      apply div_pos <;> nlinarith
    positivity
  · have hinv : Tendsto (fun r => (Real.log r)⁻¹) atTop (𝓝 0) := Real.tendsto_log_atTop.inv_tendsto_atTop
    have h := (hinv.sub (hinv.pow 2)).const_mul c
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp

theorem eq1_vi (f ρ : ℝ → ℝ) (K c r₀ : ℝ) (hK : 0 < K) (hc : 0 < c) (hr₀ : 0 < r₀)
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hP : ∀ x : Pt, r₀ ≤ rr x → lap3 (fun z => f (rr z)) x = 4 * Real.pi * K * ρ (rr x))
    (hρ : ∀ r, r₀ ≤ r → c ≤ ρ r * r ^ 2) : Tendsto f atTop atTop := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hdiff : DifferentiableOn ℝ f (Set.Ioi 0) := hf.differentiableOn (by norm_num)
  have hdiff' : DifferentiableOn ℝ (deriv f) (Set.Ioi 0) := by
    have h11 : ContDiffOn ℝ (1 + 1) f (Set.Ioi 0) := hf
    exact ((contDiffOn_succ_iff_deriv_of_isOpen hopen).1 h11).2.2.differentiableOn one_ne_zero
  have hD : ∀ s, 0 < s → HasDerivAt f (deriv f s) s := fun s hs =>
    (hdiff.differentiableAt (hopen.mem_nhds hs)).hasDerivAt
  have hD2 : ∀ s, 0 < s → HasDerivAt (deriv f) (deriv (deriv f) s) s := fun s hs =>
    (hdiff'.differentiableAt (hopen.mem_nhds hs)).hasDerivAt
  -- (1) along the axis: the radial equation for r ≥ r₀
  have hE : ∀ s, r₀ ≤ s → deriv (deriv f) s + 2 * deriv f s / s = 4 * Real.pi * K * ρ s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
    have hrr : rr (pl s 0) = s := rr_pl_axis hs0
    have h1 : ∀ᶠ t in 𝓝 (rr (pl s 0)), HasDerivAt f (deriv f t) t := by
      rw [hrr]; exact (ev_pos hs0).mono fun t ht => hD t ht
    have h2 : HasDerivAt (deriv f) (deriv (deriv f) s) (rr (pl s 0)) := by rw [hrr]; exact hD2 s hs0
    have h := hP (pl s 0) (by rw [hrr]; exact hs)
    rw [lap3_radial_of f (deriv f) _ (pl s 0) (by rw [hrr]; exact hs0.ne') h1 h2, hrr] at h
    exact h
  set k := 4 * Real.pi * K * c with hk
  have hkpos : 0 < k := by positivity
  -- H = s² f′ − k s is nondecreasing on [r₀, ∞)
  let H : ℝ → ℝ := fun s => s ^ 2 * deriv f s - k * s
  have hHd : ∀ s, 0 < s → HasDerivAt H (2 * s * deriv f s + s ^ 2 * deriv (deriv f) s - k) s := by
    intro s hs
    have := ((hasDerivAt_pow 2 s).mul (hD2 s hs)).sub ((hasDerivAt_id s).const_mul k)
    convert this using 1
    · funext t; simp [H]
    · simp
  have hHmono : MonotoneOn H (Set.Ici r₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici r₀)
    · intro s hs; exact (hHd s (lt_of_lt_of_le hr₀ hs)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hHd s (lt_trans hr₀ hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 < s := lt_trans hr₀ hs
      rw [(hHd s hs0).deriv]
      have e : 2 * s * deriv f s + s ^ 2 * deriv (deriv f) s
          = s ^ 2 * (deriv (deriv f) s + 2 * deriv f s / s) := by field_simp; ring
      rw [e, hE s hs.le]
      have h3 : 4 * Real.pi * K * c ≤ 4 * Real.pi * K * (ρ s * s ^ 2) :=
        mul_le_mul_of_nonneg_left (hρ s hs.le) (by positivity)
      nlinarith
  -- f′ ≥ k/s + D/s² on [r₀, ∞)
  set D := H r₀ with hD_def
  have hfp : ∀ s, r₀ ≤ s → k / s + D / s ^ 2 ≤ deriv f s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
    have hH := hHmono (Set.mem_Ici.2 le_rfl) hs hs
    simp only [H] at hH
    rw [div_add_div _ _ hs0.ne' (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  -- G = f − k log s + D/s is nondecreasing on [r₀, ∞)
  let G : ℝ → ℝ := fun s => f s - k * Real.log s + D / s
  have hGd : ∀ s, 0 < s → HasDerivAt G (deriv f s - k * s⁻¹ + D * (-(s ^ 2)⁻¹)) s := by
    intro s hs
    exact ((hD s hs).sub ((Real.hasDerivAt_log hs.ne').const_mul k)).add
      ((hasDerivAt_inv hs.ne').const_mul D)
  have hGmono : MonotoneOn G (Set.Ici r₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici r₀)
    · intro s hs; exact (hGd s (lt_of_lt_of_le hr₀ hs)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hGd s (lt_trans hr₀ hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 < s := lt_trans hr₀ hs
      rw [(hGd s hs0).deriv]
      have := hfp s hs.le
      have e : k / s + D / s ^ 2 = k * s⁻¹ + D * (s ^ 2)⁻¹ := by ring
      linarith
  have hlow : ∀ s, r₀ ≤ s → k * Real.log s + (G r₀ - D / s) ≤ f s := by
    intro s hs
    have := hGmono (Set.mem_Ici.2 le_rfl) hs hs
    simp only [G] at this
    linarith
  have hT : Tendsto (fun s => k * Real.log s + (G r₀ - D / s)) atTop atTop :=
    (Real.tendsto_log_atTop.const_mul_atTop hkpos).atTop_add
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id))
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop r₀).mono hlow) hT

theorem eq1 : Eq1 :=
  ⟨fun f x hx hf hf' => lap3_radial f x hx hf hf', eq1_ii, eq1_iii, eq1_lim, eq1_log_lim, eq1_vi, eq1_loglog,
    eq1_loglog_rho, eq1_loglog_lim⟩

/-! ## p. 143: the mass and Boltzmann's law -/

theorem integrand_eq (c p s : ℝ) (hp : p ≠ 2) (hs : 0 ≤ s) :
    4 * Real.pi * s ^ 2 * (c * s ^ (-p)) = 4 * Real.pi * c * s ^ (2 - p) := by
  rcases hs.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (sub_ne_zero.2 (Ne.symm hp))]; ring
  · rw [show s ^ 2 = s ^ (2 : ℝ) by exact_mod_cast (Real.rpow_natCast s 2).symm]
    rw [show (2 : ℝ) - p = 2 + -p by ring, Real.rpow_add h]; ring

theorem shell_int (c p a b : ℝ) (hp : p < 3) (hp2 : p ≠ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ s in a..b, 4 * Real.pi * s ^ 2 * (c * s ^ (-p))
      = 4 * Real.pi * c * ((b ^ (3 - p) - a ^ (3 - p)) / (3 - p)) := by
  have hcongr : Set.EqOn (fun s : ℝ => 4 * Real.pi * s ^ 2 * (c * s ^ (-p)))
      (fun s => 4 * Real.pi * c * s ^ (2 - p)) (Set.uIcc a b) := by
    intro s hs
    have : 0 ≤ s := le_trans (le_min ha hb) (Set.mem_uIcc.1 hs |>.elim (fun h => by
      exact le_trans (min_le_left a b) h.1) (fun h => le_trans (min_le_right a b) h.1))
    exact integrand_eq c p s hp2 this
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 - p))]
  rw [show (2 : ℝ) - p + 1 = 3 - p by ring]

theorem eqMass143 : EqMass143 := by
  intro K c p hK hc hp2 hp3
  have h3 : (0 : ℝ) < 3 - p := by linarith
  have hne2 : p ≠ 2 := by linarith
  refine ⟨?_, (eq1_lim K c p (mul_pos hK hc)).1 hp2 (by linarith), fun r hr => ?_⟩
  · have hC : 0 < 4 * Real.pi * c / (3 - p) := by positivity
    have hT := ((tendsto_rpow_atTop h3).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).const_mul_atTop hC
    refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [shell_int c p 1 R (by linarith) hne2 zero_le_one (by linarith), Real.one_rpow]
    field_simp; ring
  · rw [shell_int c p 0 r (by linarith) hne2 le_rfl hr.le, Real.zero_rpow h3.ne', radSol_eq]
    have hd : HasDerivAt (fun r => 4 * Real.pi * K * c / ((2 - p) * (3 - p)) * r ^ (2 - p))
        (4 * Real.pi * K * c / ((2 - p) * (3 - p)) * ((2 - p) * r ^ (2 - p - 1))) r :=
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul _
    rw [hd.deriv]
    have e : r ^ 2 * r ^ (2 - p - 1) = r ^ (3 - p) := by
      rw [show r ^ 2 = r ^ (2 : ℝ) by exact_mod_cast (Real.rpow_natCast r 2).symm, ← Real.rpow_add hr]
      ring_nf
    have a2 : (2 - p) ≠ 0 := sub_ne_zero.2 (Ne.symm hne2)
    calc r ^ 2 * (4 * Real.pi * K * c / ((2 - p) * (3 - p)) * ((2 - p) * r ^ (2 - p - 1)))
        = 4 * Real.pi * K * c / ((2 - p) * (3 - p)) * (2 - p) * (r ^ 2 * r ^ (2 - p - 1)) := by ring
      _ = _ := by rw [e]; field_simp; ring

theorem eqBoltz143 : EqBoltz143 := by
  intro ρc β φc φinf φ l hl hφ
  have hT : Tendsto (boltz ρc β φc φ) l (𝓝 (ρc * Real.exp (-β * (φinf - φc)))) :=
    tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (hφ.sub_const φc)))
  refine ⟨hT, Real.exp_pos _, fun h0 => ?_, fun x₀ hx₀ => ?_⟩
  · have hz : ρc * Real.exp (-β * (φinf - φc)) = 0 := tendsto_nhds_unique hT h0
    have hρ : ρc = 0 := (mul_eq_zero.1 hz).resolve_right (Real.exp_pos _).ne'
    exact ⟨hρ, fun x => by simp [boltz, hρ]⟩
  · simp [boltz, hx₀]

/-! ## p. 144: (2), (3) -/

theorem lap3_const (a : ℝ) (y : Pt) : lap3 (fun _ => a) y = 0 := by
  have h : ∀ c : Fin 4, pd (fun _ : Pt => a) c = fun _ => 0 := fun c => funext fun z => pd_const a c
  simp only [lap3, pd2, h, pd_const, add_zero]

theorem lap3_add_const (a : ℝ) (ψ : Pt → ℝ) (y : Pt) : lap3 (fun z => a + ψ z) y = lap3 ψ y := by
  have e : (fun z => a + ψ z) = fun z => a + 1 * ψ z := funext fun z => by ring
  simp only [lap3, e, pd2_affine, one_mul]

theorem lap3_quad (k : ℝ) (y : Pt) : lap3 (fun z => k * rr z ^ 2) y = 6 * k := by
  have e : (fun z => k * rr z ^ 2) = fun z => 0 + k * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) :=
    funext fun z => by rw [rr_sq]; ring
  simp only [lap3, e, pd2_affine, pd2_q 0 (by decide), pd2_q 1 (by decide), pd2_q 2 (by decide)]
  ring

theorem lam_phi3 (K lam ρ₀ : ℝ) (hl : lam ≠ 0) : lam * phi3 K lam ρ₀ = -(4 * Real.pi * K * ρ₀) := by
  simp only [phi3]; field_simp

/-- The field of a point mass for (2) with λ = μ², written as a function of r. -/
theorem yukawa (K M μ : ℝ) (x : Pt) (hμ : 0 < μ) (hx : rr x ≠ 0) :
    lhs2 (μ ^ 2) (fun z => -K * M * Real.exp (-μ * rr z) / rr z) x = 0
    ∧ |-K * M * Real.exp (-μ * rr x) / rr x - -K * M / rr x| ≤ |K * M| * μ := by
  have hr := rr_pos hx
  let F : ℝ → ℝ := fun s => -K * M * (Real.exp (-μ * s) * s⁻¹)
  let F₁ : ℝ → ℝ := fun s => K * M * (Real.exp (-μ * s) * (μ * s + 1) * (s ^ 2)⁻¹)
  have hF : (fun z => -K * M * Real.exp (-μ * rr z) / rr z) = fun z => F (rr z) :=
    funext fun z => by simp only [F]; ring
  have h1 : ∀ᶠ s in 𝓝 (rr x), HasDerivAt F (F₁ s) s := (ev_pos hr).mono fun s hs => by
    have := ((((hasDerivAt_id' s).const_mul (-μ)).exp).mul (hasDerivAt_inv hs.ne')).const_mul (-K * M)
    refine this.congr_deriv ?_
    simp only [F₁]; field_simp; ring
  have h2 : HasDerivAt F₁ (-K * M * Real.exp (-μ * rr x) * (μ ^ 2 * rr x ^ 2 + 2 * μ * rr x + 2) / rr x ^ 3)
      (rr x) := by
    have := (((((hasDerivAt_id' (rr x)).const_mul (-μ)).exp).mul
      (((hasDerivAt_id' (rr x)).const_mul μ).add_const 1)).mul
      ((hasDerivAt_pow 2 (rr x)).inv (pow_ne_zero 2 hr.ne'))).const_mul (K * M)
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.inv_apply]
    field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [lhs2, hF, lap3_radial_of F F₁ _ x hx h1 h2]
    simp only [F₁]
    field_simp
    ring
  · set E := Real.exp (-μ * rr x)
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hE2 : 1 - μ * rr x ≤ E := by have := Real.add_one_le_exp (-μ * rr x); linarith
    have e : -K * M * E / rr x - -K * M / rr x = K * M * ((1 - E) / rr x) := by field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (div_nonneg (by linarith) hr.le)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [div_le_iff₀ hr]; linarith

theorem eq3 : Eq3 := by
  refine ⟨fun K lam ρ₀ y hl => ?_, fun K lam ρ₀ a y hl => ?_, fun K ρ₀ h => ⟨fun a y => ?_, fun y => ?_, ?_⟩,
    fun K lam ρ₀ ψ σ y hl => ⟨?_, fun h => by rw [lhs2] at h; linarith⟩, fun K M μ x hμ hx => yukawa K M μ x hμ hx,
    fun K lam ρ₀ σ y => by rw [pd_const, neg_zero]⟩
  · rw [lhs2, lap3_const, lam_phi3 K lam ρ₀ hl]; ring
  · rw [lhs2, lap3_const]
    constructor
    · intro h
      have : lam * a = lam * phi3 K lam ρ₀ := by rw [lam_phi3 K lam ρ₀ hl]; linarith
      exact mul_left_cancel₀ hl this
    · intro h; rw [h, lam_phi3 K lam ρ₀ hl]; ring
  · rw [lap3_const]
    have : 4 * Real.pi * K * ρ₀ = 4 * Real.pi * (K * ρ₀) := by ring
    rw [this]
    exact (mul_ne_zero (by positivity) h).symm
  · rw [lap3_quad]; ring
  · rintro ⟨M, hM⟩
    set k := 2 * Real.pi / 3 * K * ρ₀
    have hk : k ≠ 0 := by
      simp only [k]
      have : 2 * Real.pi / 3 * K * ρ₀ = 2 * Real.pi / 3 * (K * ρ₀) := by ring
      rw [this]; exact mul_ne_zero (by positivity) h
    have hk' : 0 < |k| := abs_pos.2 hk
    set t := Real.sqrt ((|M| + 1) / |k|)
    have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
    have ht2 : t ^ 2 = (|M| + 1) / |k| := Real.sq_sqrt (by positivity)
    have := hM (pl t 0)
    rw [rr_pl_axis ht, abs_mul, abs_of_nonneg (sq_nonneg t), ht2] at this
    field_simp at this
    linarith [le_abs_self M]
  · rw [lhs2, lhs2, lap3_add_const]
    have hl' := lam_phi3 K lam ρ₀ hl
    constructor <;> intro h <;> nlinarith [h, hl']

/-! ## p. 145: (4), (5) and the isotropic field -/

theorem det_gIso (A B : Pt → ℝ) (y : Pt) : -(gIso A B y).det = A y ^ 3 * B y := by
  show -(Matrix.diagonal ![-A y, -A y, -A y, B y]).det = _
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val]
  ring

theorem sqrtg_gIso (A B : Pt → ℝ) (y : Pt) : sqrtg (gIso A B) y = Real.sqrt (A y ^ 3 * B y) := by
  rw [sqrtg, det_gIso]

theorem ds5_gIso (A B : Pt → ℝ) (y : Pt) (dx : Fin 4 → ℝ) :
    ds5 (gIso A B) y dx = -A y * (dx 0 ^ 2 + dx 1 ^ 2 + dx 2 ^ 2) + B y * dx 3 ^ 2 := by
  simp [ds5, gIso, Matrix.diagonal_apply, Fin.sum_univ_four]; ring

theorem P4_gIso (A B : Pt → ℝ) (m : ℝ) (y : Pt) (u : Fin 4 → ℝ) (μ : Fin 4) :
    P4 (gIso A B) m y u μ = m * Real.sqrt (A y ^ 3 * B y) * (![-A y, -A y, -A y, B y] μ * u μ) := by
  rw [P4, sqrtg_gIso]
  arith_congr
  simp [gIso, Matrix.diagonal_apply]

theorem uIso_zero (a b : ℝ) : uIso a b 0 = ![0, 0, 0, 1 / Real.sqrt b] := by
  ext i; fin_cases i <;> simp [uIso]

theorem eq4 : Eq4 := by
  intro A B m y
  refine ⟨⟨det_gIso A B y, sqrtg_gIso A B y⟩, ds5_gIso A B y, fun ha hb v hv => ?_, fun ha hb w i => ?_,
    fun ha hb => ?_⟩
  · set S := Real.sqrt (B y - A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) with hS
    have hS0 : 0 < S := Real.sqrt_pos.2 hv
    have hS2 : S ^ 2 = B y - A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := Real.sq_sqrt hv.le
    refine ⟨?_, fun i => ?_, fun i => ?_, ?_⟩
    · rw [ds5_gIso]
      simp only [uIso, ← hS]
      simp only [Matrix.cons_val]
      field_simp
      linarith
    · fin_cases i <;> simp [uIso, ← hS] <;> field_simp
    · fin_cases i <;> simp [P4_gIso, uIso, ← hS] <;> ring
    · simp [P4_gIso, uIso, ← hS]; ring
  · set W := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2
    have hfun : (fun ε : ℝ => -P4 (gIso A B) m y (uIso (A y) (B y) (ε • w)) i.castSucc)
        = fun ε => m * Real.sqrt (A y ^ 3 * B y) * A y * ((ε * w i) / Real.sqrt (B y - A y * W * ε ^ 2)) := by
      funext ε
      have hQ : B y - A y * ((ε * w 0) ^ 2 + (ε * w 1) ^ 2 + (ε * w 2) ^ 2) = B y - A y * W * ε ^ 2 := by
        simp only [W]; ring
      fin_cases i <;> simp [P4_gIso, uIso, Pi.smul_apply, smul_eq_mul, hQ] <;> ring
    have hN : HasDerivAt (fun ε : ℝ => ε * w i) (1 * w i) 0 := (hasDerivAt_id' 0).mul_const (w i)
    have hQd : HasDerivAt (fun ε : ℝ => B y - A y * W * ε ^ 2) (-(A y * W * (↑2 * 0 ^ (2 - 1)))) 0 :=
      ((hasDerivAt_pow 2 0).const_mul (A y * W)).const_sub (B y)
    have hQ0 : B y - A y * W * 0 ^ 2 ≠ 0 := by simp; exact hb.ne'
    have hD := (hN.div (hQd.sqrt hQ0) (Real.sqrt_ne_zero'.2 (by simpa using hb))).const_mul
      (m * Real.sqrt (A y ^ 3 * B y) * A y)
    have hval : m * Real.sqrt (A y ^ 3 * B y) * A y *
        ((1 * w i * Real.sqrt (B y - A y * W * 0 ^ 2) - 0 * w i * (-(A y * W * (↑2 * 0 ^ (2 - 1))) /
          (2 * Real.sqrt (B y - A y * W * 0 ^ 2)))) / Real.sqrt (B y - A y * W * 0 ^ 2) ^ 2)
        = m * Real.sqrt (A y ^ 3 * B y) * A y / Real.sqrt (B y) * w i := by
      have hsb : 0 < Real.sqrt (B y) := Real.sqrt_pos.2 hb
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_mul]
      field_simp
    rw [hfun]
    refine ⟨hD.congr_deriv hval, fun h1 => (hD.congr_deriv hval).congr_deriv ?_⟩
    rw [h1, Real.sqrt_one]; ring
  · have e : P4 (gIso A B) m y (uIso (A y) (B y) 0) 3 = m * Real.sqrt (A y ^ 3 * B y) * Real.sqrt (B y) := by
      rw [P4_gIso, uIso_zero]
      simp only [Matrix.cons_val]
      rw [show B y * (1 / Real.sqrt (B y)) = Real.sqrt (B y) by rw [mul_one_div, Real.div_sqrt]]
    refine ⟨e, fun h1 => ?_⟩
    rw [e, h1, Real.sqrt_one, mul_one]

/-! ## pp. 145–147: the inertia, the second (5), the array -/

theorem inert_eq (m A B : ℝ) (hA : 0 < A) (hAB : A ^ 3 * B = 1) : m * A / Real.sqrt B = m * A ^ 2 * Real.sqrt A := by
  have hB : 0 < B := by
    by_contra h
    have : A ^ 3 * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  have key : Real.sqrt B * (A * Real.sqrt A) = 1 := by
    have e : A * Real.sqrt A = Real.sqrt (A ^ 3) := by
      rw [show A ^ 3 = A ^ 2 * A by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hA.le]
    rw [e, ← Real.sqrt_mul hB.le, mul_comm, hAB, Real.sqrt_one]
  have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hB).ne'
  rw [div_eq_iff hsB]
  linear_combination (-(m * A)) * key

theorem sq_sqrt_rpow (A : ℝ) (hA : 0 < A) : (A ^ 2 * Real.sqrt A) ^ ((5 / 2 : ℝ)⁻¹) = A := by
  have e : A ^ 2 * Real.sqrt A = A ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show A ^ 2 = A ^ (2 : ℝ) by exact_mod_cast (Real.rpow_natCast A 2).symm,
      ← Real.rpow_add hA]
    norm_num
  rw [e, Real.rpow_rpow_inv hA.le (by norm_num)]

theorem eqInert145 : EqInert145 := by
  refine ⟨inert_eq, fun {ι} l m A B hm hev => ?_, fun m => ?_⟩
  · have hE : (fun i => m * A i / Real.sqrt (B i)) =ᶠ[l] fun i => m * A i ^ 2 * Real.sqrt (A i) :=
      hev.mono fun i hi => inert_eq m (A i) (B i) hi.1 hi.2
    have hdir : Tendsto A l (𝓝 0) → Tendsto (fun i => m * A i / Real.sqrt (B i)) l (𝓝 0) := by
      intro hA
      have h := (tendsto_const_nhds (x := m)).mul (hA.pow 2) |>.mul ((Real.continuous_sqrt.tendsto 0).comp hA)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.sqrt_zero] at h
      exact h.congr' hE.symm
    have hBinf : Tendsto A l (𝓝 0) → Tendsto B l atTop := by
      intro hA
      have hA3 : Tendsto (fun i => A i ^ 3) l (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun i hi => Set.mem_Ioi.2 (pow_pos hi.1 3)⟩
        have := hA.pow 3
        rwa [zero_pow (by norm_num)] at this
      refine hA3.inv_tendsto_nhdsGT_zero.congr' ?_
      filter_upwards [hev] with i hi
      simp only [Pi.inv_apply]
      exact (eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hi.2)).symm
    refine ⟨⟨fun h => ?_, hdir⟩, fun hA => ⟨hBinf hA, (Real.tendsto_sqrt_atTop.comp (hBinf hA)).const_mul_atTop hm⟩⟩
    · have h1 : Tendsto (fun i => m * A i ^ 2 * Real.sqrt (A i)) l (𝓝 0) := h.congr' hE
      have h2 : Tendsto (fun i => A i ^ 2 * Real.sqrt (A i)) l (𝓝 0) := by
        have := h1.const_mul m⁻¹
        rw [mul_zero] at this
        refine this.congr fun i => ?_
        field_simp
      have hc : ContinuousAt (fun t : ℝ => t ^ ((5 / 2 : ℝ)⁻¹)) 0 :=
        Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))
      have h3 := hc.tendsto.comp h2
      rw [Real.zero_rpow (by norm_num)] at h3
      refine h3.congr' ?_
      filter_upwards [hev] with i hi
      exact sq_sqrt_rpow (A i) hi.1
  · have hc : ContinuousAt (fun AB : ℝ × ℝ => m * AB.1 / Real.sqrt AB.2) (1, 1) :=
      (continuous_const.mul continuous_fst).continuousAt.div
        (Real.continuous_sqrt.comp continuous_snd).continuousAt (by simp)
    simpa using hc.tendsto

theorem eq5b : Eq5b := by
  refine ⟨fun g ρ u μ ν y => by simp [T58, T5b], fun a b ρ v μ ν => ?_, fun a b ρ hb => ⟨uIso_zero a b, ?_, ?_⟩⟩
  · fin_cases μ <;> fin_cases ν <;> simp [T5b, uIso] <;> ring
  · rw [uIso_zero]
    simp only [T5b, Matrix.cons_val]
    have h := Real.sq_sqrt hb.le
    have hs : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
    field_simp
    rw [h]
  · intro μ ν hμν
    rw [uIso_zero]
    fin_cases μ <;> fin_cases ν <;> simp [T5b] at hμν ⊢

theorem flat_eq_gIso : flatMetric = gIso (fun _ => 1) (fun _ => 1) := by
  funext y; simp [flatMetric, gIso]

theorem eqArray147 : EqArray147 := by
  refine ⟨fun y => ⟨?_, by rw [flat_eq_gIso], ?_⟩, fun m y v hv => ⟨fun i => ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [flatMetric]
  · rw [flat_eq_gIso, sqrtg_gIso]; simp
  · rw [flat_eq_gIso, P4_gIso]
    fin_cases i <;> simp [uIso] <;> ring
  · rw [flat_eq_gIso, P4_gIso, uIso_zero]; simp

/-! ## Further lemmas -/

/-- For f C² on r > 0 with the radial (1) for r ≥ r₀ and ρ ≥ 0 there, M(s) = s² f′(s) is nondecreasing on
[r₀, ∞) and, for r₀ ≤ a ≤ b, M(a)(1/a − 1/b) ≤ f(b) − f(a) ≤ M(b)(1/a − 1/b). -/
theorem radial_diff_bounds (f ρ : ℝ → ℝ) (K r₀ : ℝ) (hK : 0 < K) (hr₀ : 0 < r₀) (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hP : ∀ x : Pt, r₀ ≤ rr x → lap3 (fun z => f (rr z)) x = 4 * Real.pi * K * ρ (rr x))
    (hρ0 : ∀ r, r₀ ≤ r → 0 ≤ ρ r) :
    (∀ s, r₀ ≤ s → HasDerivAt (fun t => t ^ 2 * deriv f t) (4 * Real.pi * K * (s ^ 2 * ρ s)) s)
    ∧ MonotoneOn (fun t => t ^ 2 * deriv f t) (Set.Ici r₀)
    ∧ ∀ a b, r₀ ≤ a → a ≤ b →
      a ^ 2 * deriv f a * (a⁻¹ - b⁻¹) ≤ f b - f a ∧ f b - f a ≤ b ^ 2 * deriv f b * (a⁻¹ - b⁻¹) := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hdiff : DifferentiableOn ℝ f (Set.Ioi 0) := hf.differentiableOn (by norm_num)
  have hdiff' : DifferentiableOn ℝ (deriv f) (Set.Ioi 0) := by
    have h11 : ContDiffOn ℝ (1 + 1) f (Set.Ioi 0) := hf
    exact ((contDiffOn_succ_iff_deriv_of_isOpen hopen).1 h11).2.2.differentiableOn one_ne_zero
  have hD : ∀ s, 0 < s → HasDerivAt f (deriv f s) s := fun s hs =>
    (hdiff.differentiableAt (hopen.mem_nhds hs)).hasDerivAt
  have hD2 : ∀ s, 0 < s → HasDerivAt (deriv f) (deriv (deriv f) s) s := fun s hs =>
    (hdiff'.differentiableAt (hopen.mem_nhds hs)).hasDerivAt
  have hE : ∀ s, r₀ ≤ s → deriv (deriv f) s + 2 * deriv f s / s = 4 * Real.pi * K * ρ s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
    have hrr : rr (pl s 0) = s := rr_pl_axis hs0
    have h1 : ∀ᶠ t in 𝓝 (rr (pl s 0)), HasDerivAt f (deriv f t) t := by
      rw [hrr]; exact (ev_pos hs0).mono fun t ht => hD t ht
    have h2 : HasDerivAt (deriv f) (deriv (deriv f) s) (rr (pl s 0)) := by rw [hrr]; exact hD2 s hs0
    have h := hP (pl s 0) (by rw [hrr]; exact hs)
    rw [lap3_radial_of f (deriv f) _ (pl s 0) (by rw [hrr]; exact hs0.ne') h1 h2, hrr] at h
    exact h
  set M : ℝ → ℝ := fun t => t ^ 2 * deriv f t with hM
  have hMd : ∀ s, r₀ ≤ s → HasDerivAt M (4 * Real.pi * K * (s ^ 2 * ρ s)) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
    have h0 : HasDerivAt M (2 * s * deriv f s + s ^ 2 * deriv (deriv f) s) s := by
      have := (hasDerivAt_pow 2 s).mul (hD2 s hs0)
      convert this using 1
      simp
    have e : 2 * s * deriv f s + s ^ 2 * deriv (deriv f) s
        = s ^ 2 * (deriv (deriv f) s + 2 * deriv f s / s) := by field_simp; ring
    convert h0 using 1
    rw [e, hE s hs]
    ring
  have hMmono : MonotoneOn M (Set.Ici r₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici r₀)
    · intro s hs; exact (hMd s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hMd s hs.le).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hMd s hs.le).deriv]
      have := hρ0 s hs.le
      positivity
  refine ⟨hMd, hMmono, fun a b ha hab => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le hr₀ ha
  -- g c (t) = f t + c t⁻¹ has the derivative (M t − c)/t²
  have hg : ∀ (c t : ℝ), 0 < t → HasDerivAt (fun t => f t + c * t⁻¹) (deriv f t + c * (-(t ^ 2)⁻¹)) t :=
    fun c t ht => (hD t ht).add ((hasDerivAt_inv ht.ne').const_mul c)
  have hgcont : ∀ c : ℝ, ContinuousOn (fun t => f t + c * t⁻¹) (Set.Icc a b) := fun c t ht =>
    (hg c t (lt_of_lt_of_le ha0 ht.1)).continuousAt.continuousWithinAt
  have hgdiff : ∀ c : ℝ, DifferentiableOn ℝ (fun t => f t + c * t⁻¹) (interior (Set.Icc a b)) := by
    intro c t ht
    rw [interior_Icc] at ht
    exact (hg c t (lt_trans ha0 ht.1)).differentiableAt.differentiableWithinAt
  have hkey : ∀ (c t : ℝ), 0 < t → deriv f t + c * (-(t ^ 2)⁻¹) = (M t - c) / t ^ 2 := by
    intro c t ht
    simp only [hM]
    field_simp
    ring
  constructor
  · have hmono : MonotoneOn (fun t => f t + M a * t⁻¹) (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hgcont _) (hgdiff _)
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans ha0 ht.1
      rw [(hg _ t ht0).deriv, hkey _ t ht0]
      have : M a ≤ M t := hMmono ha (le_trans ha ht.1.le) ht.1.le
      apply div_nonneg (by linarith) (by positivity)
    have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    simp only [hM] at this ⊢
    linarith
  · have hanti : AntitoneOn (fun t => f t + M b * t⁻¹) (Set.Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (hgcont _) (hgdiff _)
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans ha0 ht.1
      rw [(hg _ t ht0).deriv, hkey _ t ht0]
      have : M t ≤ M b := hMmono (le_trans ha ht.1.le) (le_trans ha hab) ht.2.le
      apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    simp only [hM] at this ⊢
    linarith

/-- p. 143, "rascher als 1/r² … herabsinken muß, damit φ im Unendlichen einem Limes zustrebe", for a density that is
nonnegative and nonincreasing on r ≥ r₀: if the radial field f satisfies (1) there (the hypotheses of `Eq1` (vi)) and
has a finite limit L at infinity, then ρ(r) r² → 0. -/
theorem eq1_monotone_necessity (f ρ : ℝ → ℝ) (K r₀ L : ℝ) (hK : 0 < K) (hr₀ : 0 < r₀)
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hP : ∀ x : Pt, r₀ ≤ rr x → lap3 (fun z => f (rr z)) x = 4 * Real.pi * K * ρ (rr x))
    (hρ0 : ∀ r, r₀ ≤ r → 0 ≤ ρ r) (hρa : AntitoneOn ρ (Set.Ici r₀)) (hL : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun r => ρ r * r ^ 2) atTop (𝓝 0) := by
  obtain ⟨hMd, hMmono, hdb⟩ := radial_diff_bounds f ρ K r₀ hK hr₀ hf hP hρ0
  set M : ℝ → ℝ := fun t => t ^ 2 * deriv f t with hM
  set c7 : ℝ := 4 * Real.pi * K * 7 / 24 with hc7
  have hc7pos : 0 < c7 := by positivity
  let U : ℝ → ℝ := fun r => (2 * (f (2 * r) - f r) - (f (r / 2) - f (r / 4)) / 2) / c7
  -- the lower bound of M(r) − M(r/2) for a nonincreasing density
  have hlowM : ∀ r, 2 * r₀ ≤ r → c7 * (ρ r * r ^ 3) ≤ M r - M (r / 2) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hh : ∀ t, r₀ ≤ t → HasDerivAt (fun t => M t - 4 * Real.pi * K / 3 * ρ r * t ^ 3)
        (4 * Real.pi * K * (t ^ 2 * ρ t) - 4 * Real.pi * K / 3 * ρ r * (3 * t ^ 2)) t := by
      intro t ht
      have := (hMd t ht).sub ((hasDerivAt_pow 3 t).const_mul (4 * Real.pi * K / 3 * ρ r))
      convert this using 1
    have hmono : MonotoneOn (fun t => M t - 4 * Real.pi * K / 3 * ρ r * t ^ 3) (Set.Icc (r / 2) r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (r / 2) r)
      · intro t ht; exact (hh t (by linarith [ht.1])).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hh t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hh t (by linarith [ht.1])).deriv]
        have hρt : ρ r ≤ ρ t :=
          hρa (Set.mem_Ici.2 (by linarith [ht.1])) (Set.mem_Ici.2 (by linarith)) ht.2.le
        have : 0 ≤ 4 * Real.pi * K * t ^ 2 * (ρ t - ρ r) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith
    have := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    simp only at this
    rw [hc7]
    nlinarith
  have hup : ∀ r, 4 * r₀ ≤ r → ρ r * r ^ 2 ≤ U r := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have h1 := (hdb r (2 * r) (by linarith) (by linarith)).1
    have h2 := (hdb (r / 4) (r / 2) (by linarith) (by linarith)).2
    have e1 : r⁻¹ - (2 * r)⁻¹ = (2 * r)⁻¹ := by field_simp; ring
    have e2 : (r / 4)⁻¹ - (r / 2)⁻¹ = 2 * r⁻¹ := by field_simp; ring
    rw [e1] at h1
    rw [e2] at h2
    have hMr : M r ≤ 2 * r * (f (2 * r) - f r) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * r)
      simp only [hM]
      calc r ^ 2 * deriv f r = 2 * r * (r ^ 2 * deriv f r * (2 * r)⁻¹) := by field_simp
        _ ≤ 2 * r * (f (2 * r) - f r) := this
    have hMr2 : r / 2 * (f (r / 2) - f (r / 4)) ≤ M (r / 2) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ r / 2)
      simp only [hM]
      calc r / 2 * (f (r / 2) - f (r / 4)) ≤ r / 2 * ((r / 2) ^ 2 * deriv f (r / 2) * (2 * r⁻¹)) := this
        _ = (r / 2) ^ 2 * deriv f (r / 2) := by field_simp
    have hl := hlowM r (by linarith)
    have hmain : c7 * (ρ r * r ^ 2) * r ≤ (2 * (f (2 * r) - f r) - (f (r / 2) - f (r / 4)) / 2) * r := by
      nlinarith
    have hmain' : c7 * (ρ r * r ^ 2) ≤ 2 * (f (2 * r) - f r) - (f (r / 2) - f (r / 4)) / 2 :=
      le_of_mul_le_mul_right hmain hr0
    show ρ r * r ^ 2 ≤ (2 * (f (2 * r) - f r) - (f (r / 2) - f (r / 4)) / 2) / c7
    rw [le_div_iff₀ hc7pos]
    linarith
  have hU : Tendsto U atTop (𝓝 0) := by
    have t2 : Tendsto (fun r : ℝ => f (2 * r)) atTop (𝓝 L) :=
      hL.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have th : Tendsto (fun r : ℝ => f (r / 2)) atTop (𝓝 L) :=
      hL.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have tq : Tendsto (fun r : ℝ => f (r / 4)) atTop (𝓝 L) :=
      hL.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
    have := ((((t2.sub hL).const_mul 2).sub ((th.sub tq).div_const 2)).div_const c7)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [eventually_ge_atTop r₀] with r hr
    exact mul_nonneg (hρ0 r hr) (sq_nonneg r)
  · filter_upwards [eventually_ge_atTop (4 * r₀)] with r hr
    exact hup r hr

/-- `EqInert145` (ii) met on a nontrivial filter: A_n = 1/(n + 1), B_n = (n + 1)³ on ℕ along `atTop`, for m > 0. -/
theorem inert145_witness (m : ℝ) (hm : 0 < m) :
    (∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ (1 / ((n : ℝ) + 1)) ^ 3 * ((n : ℝ) + 1) ^ 3 = 1)
    ∧ Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
    ∧ Tendsto (fun n : ℕ => m * (1 / ((n : ℝ) + 1)) / Real.sqrt (((n : ℝ) + 1) ^ 3)) atTop (𝓝 0)
    ∧ Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 3) atTop atTop
    ∧ Tendsto (fun n : ℕ => m * Real.sqrt (((n : ℝ) + 1) ^ 3)) atTop atTop := by
  have hAB : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ (1 / ((n : ℝ) + 1)) ^ 3 * ((n : ℝ) + 1) ^ 3 = 1 := by
    intro n
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact ⟨by positivity, by field_simp⟩
  have hA : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := eqInert145.2.1 atTop m (fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n : ℕ => ((n : ℝ) + 1) ^ 3) hm
    (Eventually.of_forall hAB)
  exact ⟨hAB, hA, h.1.2 hA, (h.2 hA).1, (h.2 hA).2⟩

/-- `Eq5b` (ii) as a ratio: where b − a|v|² > 0 and ρ ≠ 0, T⁴⁴ ≠ 0 and T^μν/T⁴⁴ = v_μ v_ν (v₄ = 1). -/
theorem eq5b_ratio (a b ρ : ℝ) (v : Fin 3 → ℝ) (hD : 0 < b - a * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) (hρ : ρ ≠ 0) :
    T5b ρ (uIso a b v) 3 3 ≠ 0
    ∧ ∀ μ ν : Fin 4, T5b ρ (uIso a b v) μ ν / T5b ρ (uIso a b v) 3 3
      = ![v 0, v 1, v 2, 1] μ * ![v 0, v 1, v 2, 1] ν := by
  have hs : 0 < Real.sqrt (b - a * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := Real.sqrt_pos.2 hD
  have h33 : T5b ρ (uIso a b v) 3 3 ≠ 0 := by
    simp only [T5b, uIso]
    simp only [Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero hρ (by positivity)) (by positivity)
  refine ⟨h33, fun μ ν => ?_⟩
  rw [eq5b.2.1 a b ρ v μ ν, mul_assoc, mul_div_cancel_left₀ _ h33]

/-- "sehr klein" needs small v: a = 1, b = 100, v = (2, 0, 0) is timelike (b − a|v|² = 96) and, for ρ ≠ 0,
T¹⁴/T⁴⁴ = 2 and T¹¹/T⁴⁴ = 4. -/
theorem eq5b_large_v (ρ : ℝ) (hρ : ρ ≠ 0) :
    (0 : ℝ) < 100 - 1 * ((![2, 0, 0] : Fin 3 → ℝ) 0 ^ 2 + (![2, 0, 0] : Fin 3 → ℝ) 1 ^ 2
      + (![2, 0, 0] : Fin 3 → ℝ) 2 ^ 2)
    ∧ T5b ρ (uIso 1 100 ![2, 0, 0]) 0 3 / T5b ρ (uIso 1 100 ![2, 0, 0]) 3 3 = 2
    ∧ T5b ρ (uIso 1 100 ![2, 0, 0]) 0 0 / T5b ρ (uIso 1 100 ![2, 0, 0]) 3 3 = 4 := by
  have hD : (0 : ℝ) < 100 - 1 * ((![2, 0, 0] : Fin 3 → ℝ) 0 ^ 2 + (![2, 0, 0] : Fin 3 → ℝ) 1 ^ 2
      + (![2, 0, 0] : Fin 3 → ℝ) 2 ^ 2) := by norm_num
  refine ⟨hD, ?_, ?_⟩
  · rw [(eq5b_ratio 1 100 ρ ![2, 0, 0] hD hρ).2 0 3]; norm_num
  · rw [(eq5b_ratio 1 100 ρ ![2, 0, 0] hD hρ).2 0 0]; norm_num

/-- p. 146, the confinement: for m ≥ 0, a, b > 0 and b − a|v|² > 0 the fourth component of (4) is at least its value
at rest, m√(a³b)√b (`Eq4` (v)). -/
theorem energy_ge_rest (A B : Pt → ℝ) (m : ℝ) (y : Pt) (v : Fin 3 → ℝ) (hm : 0 ≤ m) (hA : 0 < A y) (hB : 0 < B y)
    (hD : 0 < B y - A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) :
    m * Real.sqrt (A y ^ 3 * B y) * Real.sqrt (B y) ≤ P4 (gIso A B) m y (uIso (A y) (B y) v) 3 := by
  rw [((eq4 A B m y).2.2.1 hA hB v hD).2.2.2, mul_div_assoc]
  have hDb : B y - A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ B y := by
    have : 0 ≤ A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by positivity
    linarith
  have hsD : 0 < Real.sqrt (B y - A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := Real.sqrt_pos.2 hD
  have key : Real.sqrt (B y) ≤ B y / Real.sqrt (B y - A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
    rw [le_div_iff₀ hsD]
    calc Real.sqrt (B y) * Real.sqrt (B y - A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))
        ≤ Real.sqrt (B y) * Real.sqrt (B y) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDb) (Real.sqrt_nonneg _)
      _ = B y := Real.mul_self_sqrt hB.le
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- p. 147, "diese aber unterscheiden sich nur wenig von den angegebenen postulierten Werten für das räumlich
Unendliche": A = 1 + 3e^{−r²}, B = A^{−3} has A³B = 1 for every r and (A, B) → (1, 1) as r → ∞, while the inertia
m A/√B is 32m at r = 0. -/
theorem inertia147_interior (m : ℝ) :
    (∀ r : ℝ, (1 + 3 * Real.exp (-r ^ 2)) ^ 3 * ((1 + 3 * Real.exp (-r ^ 2)) ^ 3)⁻¹ = 1)
    ∧ Tendsto (fun r : ℝ => ((1 + 3 * Real.exp (-r ^ 2)), ((1 + 3 * Real.exp (-r ^ 2)) ^ 3)⁻¹)) atTop
      (𝓝 ((1 : ℝ), (1 : ℝ)))
    ∧ m * (1 + 3 * Real.exp (-(0 : ℝ) ^ 2)) / Real.sqrt (((1 + 3 * Real.exp (-(0 : ℝ) ^ 2)) ^ 3)⁻¹) = 32 * m := by
  refine ⟨fun r => mul_inv_cancel₀ (by positivity), ?_, ?_⟩
  · have he : Tendsto (fun r : ℝ => Real.exp (-r ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have hA : Tendsto (fun r : ℝ => 1 + 3 * Real.exp (-r ^ 2)) atTop (𝓝 1) := by
      simpa using (he.const_mul 3).const_add 1
    have hB : Tendsto (fun r : ℝ => ((1 + 3 * Real.exp (-r ^ 2)) ^ 3)⁻¹) atTop (𝓝 1) := by
      simpa using (hA.pow 3).inv₀ (by norm_num)
    exact hA.prodMk_nhds hB
  · have h8 : Real.sqrt (((1 + 3 * Real.exp (-(0 : ℝ) ^ 2)) ^ 3)⁻¹) = 1 / 8 := by
      rw [show ((1 + 3 * Real.exp (-(0 : ℝ) ^ 2)) ^ 3)⁻¹ = (1 / 8) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h8]
    norm_num
    ring

/-- The approach to spatial infinity, r → ∞ on the points, is a nontrivial filter. -/
theorem spatialInf_neBot : (Filter.comap rr atTop).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 ht
  exact ⟨pl (max N 1) 0, by rw [rr_pl_axis (by positivity)]; exact hN _ (le_max_left _ _)⟩

/-- `EqBoltz143` (iii) needs the finite limit of φ: for φ = r, ρ_c = β = 1, φ_c = 0, the density e^{−r} tends to 0 at
spatial infinity and is 1 at the centre. -/
theorem boltz_needs_limit :
    Tendsto (boltz 1 1 0 rr) (Filter.comap rr atTop) (𝓝 0) ∧ boltz 1 1 0 rr 0 = 1 := by
  constructor
  · have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_comap : Tendsto rr (Filter.comap rr atTop) atTop)
    refine h.congr fun x => ?_
    simp [boltz]
  · simp [boltz, rr]

end Einstein1917.Kosmologie
