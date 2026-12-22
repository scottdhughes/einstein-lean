import EinsteinFormal.Grundlage1916.Statements38b

/-!
# Proofs: 3D Newtonian and retarded potential integrals of a homogeneous sphere, leg 38b

Proves `EinsteinFormal.Grundlage1916.Statements38b`: `eqSphericalWave`, `eqBallPotIntegral`, and
`eqRetardedBallPot`.
-/

namespace Einstein1916.Grundlage

open MeasureTheory Set Filter Topology Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2)
open Einstein1915.Nov18 (rr)

/-! ## 1. Partial derivative helpers and spherical wave equation -/

private lemma pd_congr_nhds {f g : Pt → ℝ} {c : Fin 4} {x : Pt} (h : f =ᶠ[𝓝 x] g) :
    pd f c x = pd g c x := by
  simp only [pd, h.fderiv_eq]

private lemma pd2_congr_nhds {f g : Pt → ℝ} {a b : Fin 4} {x : Pt} (h : f =ᶠ[𝓝 x] g) :
    pd2 f a b x = pd2 g a b x := by
  unfold pd2
  apply pd_congr_nhds
  filter_upwards [h.eventually_nhds] with z hz
  exact pd_congr_nhds hz

private lemma lap3_congr_nhds {f g : Pt → ℝ} {x : Pt} (h : f =ᶠ[𝓝 x] g) :
    lap3 f x = lap3 g x := by
  simp only [lap3, pd2_congr_nhds h]

private lemma dalembert_congr_nhds {f g : Pt → ℝ} {x : Pt} (h : f =ᶠ[𝓝 x] g) :
    dalembert f x = dalembert g x := by
  simp only [dalembert, lap3_congr_nhds h, pd2_congr_nhds h]

private lemma pd_eq_deriv_line {f : Pt → ℝ} {c : Fin 4} {x : Pt} {d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (x + t • (Pi.single c 1 : Pt))) d 0) :
    pd f c x = d := by
  have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.single c 1 : Pt)) (Pi.single c 1 : Pt) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c 1 : Pt)).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (Pi.single c 1 : Pt)) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • (Pi.single c 1 : Pt)))
      (fderiv ℝ f x (Pi.single c 1 : Pt)) 0 :=
    hf'.comp_hasDerivAt 0 hline
  exact hcomp.unique hd

private lemma hasDerivAt_coord_line (x : Pt) (c i : Fin 4) :
    HasDerivAt (fun t : ℝ => (x + t • (Pi.single c 1 : Pt)) i) (if i = c then 1 else 0) 0 := by
  have hfun : (fun t : ℝ => (x + t • (Pi.single c 1 : Pt)) i)
      = fun t => x i + t * (if i = c then 1 else 0) := by
    ext t
    simp [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = c then (1 : ℝ) else 0)).const_add (x i)

private lemma rr_pos_of_ne {x : Pt} (hx : rr x ≠ 0) : 0 < rr x :=
  lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)

private lemma rr_sq_sum (x : Pt) : rr x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma continuous_rr : Continuous rr := by
  unfold rr; fun_prop

private lemma differentiableAt_rr {x : Pt} (hx : rr x ≠ 0) : DifferentiableAt ℝ rr x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
    intro h0; apply hx; simp [rr, h0]
  have hd : DifferentiableAt ℝ (fun z : Pt => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) x := by fun_prop
  exact hd.sqrt hsq

private lemma hasDerivAt_rr_line {x : Pt} (hx : rr x ≠ 0) (c : Fin 4) :
    HasDerivAt (fun t : ℝ => rr (x + t • (Pi.single c 1 : Pt)))
      (if c = 3 then 0 else x c / rr x) 0 := by
  have hsq_ne : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
    intro h0; apply hx; simp [rr, h0]
  have h0 := (hasDerivAt_coord_line x c 0).pow 2
  have h1 := (hasDerivAt_coord_line x c 1).pow 2
  have h2 := (hasDerivAt_coord_line x c 2).pow 2
  have hsum := (h0.add h1).add h2
  have hsq : HasDerivAt (fun t : ℝ => rr (x + t • (Pi.single c 1 : Pt)))
      ((2 * x 0 ^ (2 - 1) * (if (0 : Fin 4) = c then 1 else 0)
        + 2 * x 1 ^ (2 - 1) * (if (1 : Fin 4) = c then 1 else 0)
        + 2 * x 2 ^ (2 - 1) * (if (2 : Fin 4) = c then 1 else 0))
        / (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))) 0 := by
    simpa [rr, zero_smul, add_zero] using hsum.sqrt (by simpa [zero_smul, add_zero] using hsq_ne)
  have hval : (2 * x 0 ^ (2 - 1) * (if (0 : Fin 4) = c then 1 else 0)
      + 2 * x 1 ^ (2 - 1) * (if (1 : Fin 4) = c then 1 else 0)
      + 2 * x 2 ^ (2 - 1) * (if (2 : Fin 4) = c then 1 else 0))
      / (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))
      = if c = 3 then 0 else x c / rr x := by
    change _ / (2 * rr x) = _
    fin_cases c <;> simp <;> ring
  rwa [hval] at hsq

set_option maxHeartbeats 1000000 in
private lemma pd_spherical {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) {z : Pt} (hz : rr z ≠ 0)
    (c : Fin 4) :
    pd (fun w => f (w 3 + s * rr w) / rr w) c z =
      if c = 3 then deriv f (z 3 + s * rr z) / rr z
      else z c * (s * rr z * deriv f (z 3 + s * rr z) - f (z 3 + s * rr z)) / rr z ^ 3 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdiff_τ : DifferentiableAt ℝ (fun w : Pt => w 3 + s * rr w) z :=
    (differentiableAt_apply 3 z).add ((differentiableAt_rr hz).const_mul s)
  have hdiff_fτ : DifferentiableAt ℝ (fun w : Pt => f (w 3 + s * rr w)) z :=
    (hf1 (z 3 + s * rr z)).comp z hdiff_τ
  have hdiff_u : DifferentiableAt ℝ (fun w : Pt => f (w 3 + s * rr w) / rr w) z := by
    have h : DifferentiableAt ℝ (fun w : Pt => f (w 3 + s * rr w) * (rr w)⁻¹) z :=
      hdiff_fτ.mul ((differentiableAt_rr hz).inv hz)
    have heq : (fun w : Pt => f (w 3 + s * rr w) * (rr w)⁻¹) = fun w => f (w 3 + s * rr w) / rr w :=
      funext fun w => (div_eq_mul_inv _ _).symm
    rwa [heq] at h
  have hd_r := hasDerivAt_rr_line hz c
  have hd_t := hasDerivAt_coord_line z c 3
  have hd_τ : HasDerivAt (fun t : ℝ => (z + t • (Pi.single c 1 : Pt)) 3 + s * rr (z + t • (Pi.single c 1 : Pt)))
      ((if (3 : Fin 4) = c then 1 else 0) + s * (if c = 3 then 0 else z c / rr z)) 0 :=
    hd_t.add (hd_r.const_mul s)
  have hd_f : HasDerivAt (fun t : ℝ => f ((z + t • (Pi.single c 1 : Pt)) 3 + s * rr (z + t • (Pi.single c 1 : Pt))))
      (deriv f (z 3 + s * rr z) * ((if (3 : Fin 4) = c then 1 else 0) + s * (if c = 3 then 0 else z c / rr z))) 0 := by
    have h1 : HasDerivAt f (deriv f ((z + (0 : ℝ) • (Pi.single c 1 : Pt)) 3 + s * rr (z + (0 : ℝ) • (Pi.single c 1 : Pt))))
        ((z + (0 : ℝ) • (Pi.single c 1 : Pt)) 3 + s * rr (z + (0 : ℝ) • (Pi.single c 1 : Pt))) := by
      simpa using (hf1 (z 3 + s * rr z)).hasDerivAt
    have hc := h1.comp 0 hd_τ
    have hval : deriv f ((z + (0 : ℝ) • (Pi.single c 1 : Pt)) 3 + s * rr (z + (0 : ℝ) • (Pi.single c 1 : Pt)))
        * ((if (3 : Fin 4) = c then 1 else 0) + s * (if c = 3 then 0 else z c / rr z))
        = deriv f (z 3 + s * rr z) * ((if (3 : Fin 4) = c then 1 else 0) + s * (if c = 3 then 0 else z c / rr z)) := by
      simp
    rw [hval] at hc
    exact hc
  have hd_div : HasDerivAt (fun t : ℝ => f ((z + t • (Pi.single c 1 : Pt)) 3 + s * rr (z + t • (Pi.single c 1 : Pt)))
        / rr (z + t • (Pi.single c 1 : Pt)))
      ((deriv f (z 3 + s * rr z) * ((if (3 : Fin 4) = c then 1 else 0) + s * (if c = 3 then 0 else z c / rr z)) * rr z
        - f (z 3 + s * rr z) * (if c = 3 then 0 else z c / rr z)) / rr z ^ 2) 0 := by
    have hc := hd_f.div hd_r (by simpa using hz)
    have hval : (deriv f (z 3 + s * rr z) * ((if (3 : Fin 4) = c then 1 else 0) + s * (if c = 3 then 0 else z c / rr z))
          * rr (z + (0 : ℝ) • (Pi.single c 1 : Pt))
          - f ((z + (0 : ℝ) • (Pi.single c 1 : Pt)) 3 + s * rr (z + (0 : ℝ) • (Pi.single c 1 : Pt)))
            * (if c = 3 then 0 else z c / rr z)) / rr (z + (0 : ℝ) • (Pi.single c 1 : Pt)) ^ 2
        = (deriv f (z 3 + s * rr z) * ((if (3 : Fin 4) = c then 1 else 0) + s * (if c = 3 then 0 else z c / rr z)) * rr z
          - f (z 3 + s * rr z) * (if c = 3 then 0 else z c / rr z)) / rr z ^ 2 := by simp
    rw [hval] at hc
    exact hc
  rw [pd_eq_deriv_line hdiff_u hd_div]
  by_cases hc : c = 3
  · subst hc; simp; field_simp [hz]
  · have hc' : (3 : Fin 4) ≠ c := fun h => hc h.symm
    simp only [hc, hc', ↓reduceIte]
    field_simp [hz]
    ring

set_option maxHeartbeats 1000000 in
theorem eqSphericalWave : EqSphericalWave := by
  intro f s x hs hf hx
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'1 : Differentiable ℝ (deriv f) := by
    have h1 : ContDiff ℝ 1 (deriv f) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
    exact h1.differentiable (by norm_num)
  set u : Pt → ℝ := fun w => f (w 3 + s * rr w) / rr w
  set τ : Pt → ℝ := fun w => w 3 + s * rr w
  have hopen : IsOpen {w : Pt | rr w ≠ 0} := isOpen_ne.preimage continuous_rr
  have hmem : {w : Pt | rr w ≠ 0} ∈ 𝓝 x := hopen.mem_nhds hx
  have hpd2_space : ∀ i : Fin 4, i ≠ 3 →
      pd2 u i i x =
        (rr x ^ 2 - 3 * x i ^ 2) / rr x ^ 5 * (s * rr x * deriv f (τ x) - f (τ x))
        + (x i ^ 2 / rr x ^ 3) * (s ^ 2 * deriv (deriv f) (τ x)) := by
    intro i hi
    have hev : pd u i =ᶠ[𝓝 x]
        fun w => w i * (s * rr w * deriv f (τ w) - f (τ w)) / rr w ^ 3 := by
      filter_upwards [hmem] with w hw
      rw [pd_spherical hf s hw i, ite_eq_right_iff.mpr (fun h => absurd h hi)]
    rw [pd2, pd_congr_nhds hev]
    have hdiff_r := differentiableAt_rr hx
    have hdiff_τ : DifferentiableAt ℝ τ x := (differentiableAt_apply 3 x).add (hdiff_r.const_mul s)
    have hdiff_fτ : DifferentiableAt ℝ (fun w : Pt => f (τ w)) x := (hf1 (τ x)).comp x hdiff_τ
    have hdiff_f'τ : DifferentiableAt ℝ (fun w : Pt => deriv f (τ w)) x := (hf'1 (τ x)).comp x hdiff_τ
    have hdiff_g : DifferentiableAt ℝ
        (fun w => w i * (s * rr w * deriv f (τ w) - f (τ w)) / rr w ^ 3) x := by
      have h : DifferentiableAt ℝ
          (fun w => w i * (s * rr w * deriv f (τ w) - f (τ w)) * (rr w ^ 3)⁻¹) x :=
        ((differentiableAt_apply i x).mul (((hdiff_r.const_mul s).mul hdiff_f'τ).sub hdiff_fτ)).mul
          ((hdiff_r.fun_pow 3).inv (pow_ne_zero 3 hx))
      have heq : (fun w => w i * (s * rr w * deriv f (τ w) - f (τ w)) * (rr w ^ 3)⁻¹)
          = fun w => w i * (s * rr w * deriv f (τ w) - f (τ w)) / rr w ^ 3 :=
        funext fun w => (div_eq_mul_inv _ _).symm
      rwa [heq] at h
    have hd_r : HasDerivAt (fun t : ℝ => rr (x + t • (Pi.single i 1 : Pt))) (x i / rr x) 0 := by
      have h := hasDerivAt_rr_line hx i
      rwa [ite_eq_right_iff.mpr (fun heq => absurd heq hi)] at h
    have hd_xi : HasDerivAt (fun t : ℝ => (x + t • (Pi.single i 1 : Pt)) i) 1 0 := by
      have h := hasDerivAt_coord_line x i i
      rwa [ite_eq_left_iff.mpr (fun heq => absurd rfl heq)] at h
    have hd_t : HasDerivAt (fun t : ℝ => (x + t • (Pi.single i 1 : Pt)) 3) 0 0 := by
      have hi' : (3 : Fin 4) ≠ i := fun h => hi h.symm
      have h := hasDerivAt_coord_line x i 3
      rwa [ite_eq_right_iff.mpr (fun heq => absurd heq hi')] at h
    have hd_τ : HasDerivAt (fun t : ℝ => τ (x + t • (Pi.single i 1 : Pt))) (s * (x i / rr x)) 0 := by
      have h := hd_t.add (hd_r.const_mul s)
      rwa [zero_add] at h
    have hd_f : HasDerivAt (fun t : ℝ => f (τ (x + t • (Pi.single i 1 : Pt))))
        (deriv f (τ x) * (s * (x i / rr x))) 0 := by
      have h1 : HasDerivAt f (deriv f (τ (x + (0 : ℝ) • (Pi.single i 1 : Pt))))
          (τ (x + (0 : ℝ) • (Pi.single i 1 : Pt))) := by
        simpa [τ] using (hf1 (τ x)).hasDerivAt
      have hc := h1.comp 0 hd_τ
      have hval : deriv f (τ (x + (0 : ℝ) • (Pi.single i 1 : Pt))) * (s * (x i / rr x))
          = deriv f (τ x) * (s * (x i / rr x)) := by simp [τ]
      rw [hval] at hc; exact hc
    have hd_f' : HasDerivAt (fun t : ℝ => deriv f (τ (x + t • (Pi.single i 1 : Pt))))
        (deriv (deriv f) (τ x) * (s * (x i / rr x))) 0 := by
      have h1 : HasDerivAt (deriv f) (deriv (deriv f) (τ (x + (0 : ℝ) • (Pi.single i 1 : Pt))))
          (τ (x + (0 : ℝ) • (Pi.single i 1 : Pt))) := by
        simpa [τ] using (hf'1 (τ x)).hasDerivAt
      have hc := h1.comp 0 hd_τ
      have hval : deriv (deriv f) (τ (x + (0 : ℝ) • (Pi.single i 1 : Pt))) * (s * (x i / rr x))
          = deriv (deriv f) (τ x) * (s * (x i / rr x)) := by simp [τ]
      rw [hval] at hc; exact hc
    have hd_br := ((hd_r.const_mul s).mul hd_f').sub hd_f
    have hd_num := hd_xi.mul hd_br
    have hd_den := hd_r.pow 3
    have hd_q := hd_num.div hd_den (by simpa using pow_ne_zero 3 hx)
    rw [pd_eq_deriv_line hdiff_g hd_q]
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, zero_smul, add_zero]
    have h31 : (3 : ℕ) - 1 = 2 := rfl
    rw [h31]
    field_simp [hx]
    ring
  have hpd2_time : pd2 u 3 3 x = deriv (deriv f) (τ x) / rr x := by
    have hev : pd u 3 =ᶠ[𝓝 x] fun w => deriv f (τ w) / rr w := by
      filter_upwards [hmem] with w hw
      rw [pd_spherical hf s hw 3, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    rw [pd2, pd_congr_nhds hev]
    have hdiff_r := differentiableAt_rr hx
    have hdiff_τ : DifferentiableAt ℝ τ x := (differentiableAt_apply 3 x).add (hdiff_r.const_mul s)
    have hdiff_f'τ : DifferentiableAt ℝ (fun w : Pt => deriv f (τ w)) x := (hf'1 (τ x)).comp x hdiff_τ
    have hdiff_g : DifferentiableAt ℝ (fun w => deriv f (τ w) / rr w) x := by
      have h : DifferentiableAt ℝ (fun w => deriv f (τ w) * (rr w)⁻¹) x :=
        hdiff_f'τ.mul (hdiff_r.inv hx)
      have heq : (fun w => deriv f (τ w) * (rr w)⁻¹) = fun w => deriv f (τ w) / rr w :=
        funext fun w => (div_eq_mul_inv _ _).symm
      rwa [heq] at h
    have hd_r : HasDerivAt (fun t : ℝ => rr (x + t • (Pi.single 3 1 : Pt))) 0 0 := by
      have h := hasDerivAt_rr_line hx 3
      rwa [ite_eq_left_iff.mpr (fun heq => absurd rfl heq)] at h
    have hd_t : HasDerivAt (fun t : ℝ => (x + t • (Pi.single 3 1 : Pt)) 3) 1 0 := by
      have h := hasDerivAt_coord_line x 3 3
      rwa [ite_eq_left_iff.mpr (fun heq => absurd rfl heq)] at h
    have hd_τ : HasDerivAt (fun t : ℝ => τ (x + t • (Pi.single 3 1 : Pt))) 1 0 := by
      have h := hd_t.add (hd_r.const_mul s)
      have hval : (1 : ℝ) + s * 0 = 1 := by ring
      rwa [hval] at h
    have hd_f' : HasDerivAt (fun t : ℝ => deriv f (τ (x + t • (Pi.single 3 1 : Pt))))
        (deriv (deriv f) (τ x)) 0 := by
      have h1 : HasDerivAt (deriv f) (deriv (deriv f) (τ (x + (0 : ℝ) • (Pi.single 3 1 : Pt))))
          (τ (x + (0 : ℝ) • (Pi.single 3 1 : Pt))) := by
        simpa [τ] using (hf'1 (τ x)).hasDerivAt
      have hc := h1.comp 0 hd_τ
      have hval : deriv (deriv f) (τ (x + (0 : ℝ) • (Pi.single 3 1 : Pt))) * 1 = deriv (deriv f) (τ x) := by
        simp [τ]
      rw [hval] at hc; exact hc
    have hd_q : HasDerivAt (fun t : ℝ => deriv f (τ (x + t • (Pi.single 3 1 : Pt)))
          / rr (x + t • (Pi.single 3 1 : Pt)))
        ((deriv (deriv f) (τ x) * rr x - deriv f (τ x) * 0) / rr x ^ 2) 0 := by
      have hc := hd_f'.div hd_r (by simpa using hx)
      have hval : (deriv (deriv f) (τ x) * rr (x + (0 : ℝ) • (Pi.single 3 1 : Pt))
            - deriv f (τ (x + (0 : ℝ) • (Pi.single 3 1 : Pt))) * 0)
            / rr (x + (0 : ℝ) • (Pi.single 3 1 : Pt)) ^ 2
          = (deriv (deriv f) (τ x) * rr x - deriv f (τ x) * 0) / rr x ^ 2 := by simp
      rw [hval] at hc; exact hc
    rw [pd_eq_deriv_line hdiff_g hd_q]
    field_simp [hx]
    ring
  unfold dalembert lap3
  rw [hpd2_space 0 (by decide), hpd2_space 1 (by decide), hpd2_space 2 (by decide), hpd2_time, hs2]
  have hsq : x 0 ^ 2 = rr x ^ 2 - x 1 ^ 2 - x 2 ^ 2 := by linarith [rr_sq_sum x]
  field_simp [hx]
  rw [hsq]
  ring

/-! ## 2. Orthogonal invariance and cylindrical + 2D polar reduction -/

private noncomputable def dist3Axis (r : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + (r - y 2) ^ 2)

private lemma ortho3_col2 (n₀ n₁ n₂ : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 = 1) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧ Q.det = 1
      ∧ Q 0 2 = n₀ ∧ Q 1 2 = n₁ ∧ Q 2 2 = n₂ := by
  by_cases h01 : n₀ ^ 2 + n₁ ^ 2 = 0
  · have hn0 : n₀ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁]
    have hn1 : n₁ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁]
    have hn2sq : n₂ ^ 2 = 1 := by nlinarith
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, n₂, 0], ![0, 0, n₂]]
    refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Q, Matrix.mul_apply, Fin.sum_univ_three]; try nlinarith [hn2sq])
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Q, Matrix.mul_apply, Fin.sum_univ_three]; try nlinarith [hn2sq])
    · simp [Q, Matrix.det_fin_three]; nlinarith [hn2sq]
    · simp [Q, hn0]
    · simp [Q, hn1]
    · simp [Q]
  · have hspos : 0 < n₀ ^ 2 + n₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
    set s := Real.sqrt (n₀ ^ 2 + n₁ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hspos
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs_sq : s ^ 2 = n₀ ^ 2 + n₁ ^ 2 := Real.sq_sqrt hspos.le
    have hsn : n₂ ^ 2 = 1 - s ^ 2 := by linarith
    have hs4 : s ^ 4 = (n₀ ^ 2 + n₁ ^ 2) ^ 2 := by rw [← hs_sq]; ring
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![
        ![-n₁ / s, -n₀ * n₂ / s, n₀],
        ![n₀ / s, -n₁ * n₂ / s, n₁],
        ![0, s, n₂]]
    refine ⟨Q, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j
      all_goals
        simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
        try field_simp [hs_ne]
        try simp only [hsn]
        try simp only [hs_sq, hs4]
        ring
    · ext i j; fin_cases i <;> fin_cases j
      all_goals
        simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
        try field_simp [hs_ne]
        try simp only [hsn]
        try simp only [hs_sq]
        ring
    · simp [Q, Matrix.det_fin_three]
      field_simp [hs_ne]
      nlinarith [hs_sq, hn]

private lemma ortho3_sq_norm (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (v : Fin 3 → ℝ) :
    (Q.mulVec v 0) ^ 2 + (Q.mulVec v 1) ^ 2 + (Q.mulVec v 2) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  have hdot : dotProduct (Q.mulVec v) (Q.mulVec v) = dotProduct v v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQ, Matrix.vecMul_one]
  simpa [dotProduct, Fin.sum_univ_three, sq] using hdot

private noncomputable def ortho3Equiv (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ1 : Q.transpose * Q = 1) (hQ2 : Q * Q.transpose = 1) :
    (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  (LinearEquiv.ofLinearMap (Matrix.toLin' Q) (Matrix.toLin' Q.transpose)
      (by rw [← Matrix.toLin'_mul, hQ2, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hQ1, Matrix.toLin'_one])).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private lemma ortho3Equiv_apply (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ1 : Q.transpose * Q = 1) (hQ2 : Q * Q.transpose = 1) (y : Fin 3 → ℝ) :
    ortho3Equiv Q hQ1 hQ2 y = Q.mulVec y := rfl

private lemma ortho3_measurePreserving (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ1 : Q.transpose * Q = 1) (hQ2 : Q * Q.transpose = 1) (hdet : Q.det = 1) :
    MeasurePreserving (ortho3Equiv Q hQ1 hQ2) volume volume := by
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' Q) (Matrix.toLin' Q.transpose)
      (by rw [← Matrix.toLin'_mul, hQ2, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hQ1, Matrix.toLin'_one])
  have hmeas : Measurable (ortho3Equiv Q hQ1 hQ2) := (ortho3Equiv Q hQ1 hQ2).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure (Fin 3 → ℝ))) e s
  have hdet_lin : LinearMap.det (e.symm : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = 1 := by
    change LinearMap.det (Matrix.toLin' Q.transpose) = 1
    rw [LinearMap.det_toLin', Matrix.det_transpose, hdet]
  rw [hdet_lin, abs_one, ENNReal.ofReal_one, one_mul] at hpre
  exact hpre

private lemma exists_ortho_to_axis (R : ℝ) (x : Pt) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧ Q.det = 1
      ∧ (∀ y : Fin 3 → ℝ, Q.mulVec y ∈ ball3 R ↔ y ∈ ball3 R)
      ∧ (∀ y : Fin 3 → ℝ, dist3Pt x (Q.mulVec y) = dist3Axis (rr x) y) := by
  by_cases hrx : rr x = 0
  · refine ⟨1, by simp, by simp, Matrix.det_one, fun y => by simp, fun y => ?_⟩
    have hx0 : x 0 = 0 := by
      have := rr_sq_sum x; rw [hrx] at this; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx1 : x 1 = 0 := by
      have := rr_sq_sum x; rw [hrx] at this; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx2 : x 2 = 0 := by
      have := rr_sq_sum x; rw [hrx] at this; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    simp [dist3Pt, dist3Axis, hrx, hx0, hx1, hx2]
  · have hunit : (x 0 / rr x) ^ 2 + (x 1 / rr x) ^ 2 + (x 2 / rr x) ^ 2 = 1 := by
      field_simp [hrx]
      linarith [rr_sq_sum x]
    obtain ⟨Q, hQ1, hQ2, hdet, h0, h1, h2⟩ := ortho3_col2 (x 0 / rr x) (x 1 / rr x) (x 2 / rr x) hunit
    refine ⟨Q, hQ1, hQ2, hdet, ?_, ?_⟩
    · intro y
      simp only [ball3, mem_ofPred_eq, ortho3_sq_norm Q hQ1 y]
    · intro y
      have hQx : Q.mulVec ![0, 0, rr x] = ![x 0, x 1, x 2] := by
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2, div_mul_cancel₀ _ hrx]
      have hsub : Q.mulVec (![0, 0, rr x] - y) = ![x 0, x 1, x 2] - Q.mulVec y := by
        rw [Matrix.mulVec_sub, hQx]
      have hsq := ortho3_sq_norm Q hQ1 (![0, 0, rr x] - y)
      rw [hsub] at hsq
      unfold dist3Pt dist3Axis
      congr 1
      have h1' : (![x 0, x 1, x 2] - Q.mulVec y) 0 = x 0 - Q.mulVec y 0 := rfl
      have h2' : (![x 0, x 1, x 2] - Q.mulVec y) 1 = x 1 - Q.mulVec y 1 := rfl
      have h3' : (![x 0, x 1, x 2] - Q.mulVec y) 2 = x 2 - Q.mulVec y 2 := rfl
      have h4' : (![0, 0, rr x] - y) 0 = -y 0 := by simp
      have h5' : (![0, 0, rr x] - y) 1 = -y 1 := by simp
      have h6' : (![0, 0, rr x] - y) 2 = rr x - y 2 := by simp
      rw [h1', h2', h3', h4', h5', h6'] at hsq
      linarith

private noncomputable def e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma e3_symm_apply (z u v : ℝ) :
    e3.symm (z, (u, v)) 0 = u ∧ e3.symm (z, (u, v)) 1 = v ∧ e3.symm (z, (u, v)) 2 = z := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

private lemma measurePreserving_e3 : MeasurePreserving e3 volume volume := by
  unfold e3
  exact ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)

private lemma measurableSet_ball3 (R : ℝ) : MeasurableSet (ball3 R) := by
  unfold ball3
  exact isClosed_le (by fun_prop) continuous_const |>.measurableSet

private lemma lintegral_inv_dist3Axis_lt_top {R : ℝ} (hR : 0 < R) (r : ℝ) :
    ∫⁻ y in ball3 R, ENNReal.ofReal (1 / dist3Axis r y) < ⊤ := by
  have hmp := measurePreserving_e3.symm
  rw [← lintegral_indicator (measurableSet_ball3 R)]
  have hmeas_ind : Measurable ((ball3 R).indicator (fun y : Fin 3 → ℝ => ENNReal.ofReal (1 / dist3Axis r y))) := by
    refine Measurable.indicator ?_ (measurableSet_ball3 R)
    unfold dist3Axis; fun_prop
  rw [← hmp.lintegral_comp hmeas_ind]
  rw [Measure.volume_eq_prod, lintegral_prod]
  · refine lt_of_le_of_lt (lintegral_mono (g := (Ioo (-R) R).indicator (fun _ => ENNReal.ofReal (2 * Real.pi * R))) fun z => ?_) ?_
    · by_cases hz : |z| < R
      · have hpos : 0 < R ^ 2 - z ^ 2 := by nlinarith [abs_lt.mp hz]
        set a := Real.sqrt (R ^ 2 - z ^ 2)
        have ha_pos : 0 < a := Real.sqrt_pos.mpr hpos
        have ha_sq : a ^ 2 = R ^ 2 - z ^ 2 := Real.sq_sqrt hpos.le
        have hpol := lintegral_comp_polarCoord_symm
          (fun p : ℝ × ℝ => (ball3 R).indicator (fun y => ENNReal.ofReal (1 / dist3Axis r y)) (e3.symm (z, p)))
        rw [← hpol]
        have hle : ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • (ball3 R).indicator (fun y => ENNReal.ofReal (1 / dist3Axis r y))
              (e3.symm (z, polarCoord.symm p))
            ≤ ENNReal.ofReal (2 * Real.pi * R) := by
          have hsub : ∫⁻ p in polarCoord.target,
              ENNReal.ofReal p.1 • (ball3 R).indicator (fun y => ENNReal.ofReal (1 / dist3Axis r y))
                (e3.symm (z, polarCoord.symm p))
              ≤ ∫⁻ p in (Ioc (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi), (1 : ENNReal) := by
            rw [← lintegral_indicator polarCoord.open_target.measurableSet,
                ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
            refine lintegral_mono fun ⟨ρ, θ⟩ => ?_
            by_cases ht : (ρ, θ) ∈ polarCoord.target
            · rw [indicator_of_mem ht]
              have hρ_pos : 0 < ρ := ht.1
              have hθ_mem : θ ∈ Ioo (-Real.pi) Real.pi := ht.2
              have hxy_sq : (polarCoord.symm (ρ, θ)).1 ^ 2 + (polarCoord.symm (ρ, θ)).2 ^ 2 = ρ ^ 2 := by
                simp only [polarCoord_symm_apply]
                have := Real.cos_sq_add_sin_sq θ
                nlinarith
              have he3_0 : e3.symm (z, polarCoord.symm (ρ, θ)) 0 = (polarCoord.symm (ρ, θ)).1 := rfl
              have he3_1 : e3.symm (z, polarCoord.symm (ρ, θ)) 1 = (polarCoord.symm (ρ, θ)).2 := rfl
              have he3_2 : e3.symm (z, polarCoord.symm (ρ, θ)) 2 = z := rfl
              by_cases hball : e3.symm (z, polarCoord.symm (ρ, θ)) ∈ ball3 R
              · rw [indicator_of_mem hball]
                have hρ_le_a : ρ ≤ a := by
                  simp only [ball3, mem_ofPred_eq, he3_0, he3_1, he3_2, hxy_sq] at hball
                  have hρ2 : ρ ^ 2 ≤ a ^ 2 := by linarith
                  nlinarith [ha_pos, hρ_pos]
                have hmem_box : (ρ, θ) ∈ Ioc 0 a ×ˢ Ioo (-Real.pi) Real.pi :=
                  ⟨⟨hρ_pos, hρ_le_a⟩, hθ_mem⟩
                rw [indicator_of_mem hmem_box]
                simp only [smul_eq_mul]
                rw [← ENNReal.ofReal_mul hρ_pos.le]
                have hbd : ρ * (1 / dist3Axis r (e3.symm (z, polarCoord.symm (ρ, θ)))) ≤ 1 := by
                  have hd : dist3Axis r (e3.symm (z, polarCoord.symm (ρ, θ)))
                      = Real.sqrt (ρ ^ 2 + (r - z) ^ 2) := by
                    simp only [dist3Axis, he3_0, he3_1, he3_2, hxy_sq]
                  rw [hd]
                  have hge : ρ ≤ Real.sqrt (ρ ^ 2 + (r - z) ^ 2) :=
                    (Real.sqrt_sq hρ_pos.le).symm.trans_le
                      (Real.sqrt_le_sqrt (by linarith [sq_nonneg (r - z)]))
                  have hpos_d : 0 < Real.sqrt (ρ ^ 2 + (r - z) ^ 2) := lt_of_lt_of_le hρ_pos hge
                  rw [mul_one_div, div_le_one hpos_d]
                  exact hge
                exact (ENNReal.ofReal_le_ofReal hbd).trans_eq ENNReal.ofReal_one
              · rw [indicator_of_notMem hball, smul_zero]; exact bot_le
            · rw [indicator_of_notMem ht]; exact bot_le
          refine hsub.trans ?_
          rw [setLIntegral_one, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
          rw [sub_zero, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul ha_pos.le]
          have ha_le_R : a ≤ R := by
            have : a ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg z]
            nlinarith [ha_pos, hR]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
        exact hle.trans_eq (indicator_of_mem (Set.mem_Ioo.mpr (abs_lt.mp hz))
          (fun _ : ℝ => ENNReal.ofReal (2 * Real.pi * R))).symm
      · have hzero : ∫⁻ p : ℝ × ℝ,
            (ball3 R).indicator (fun y => ENNReal.ofReal (1 / dist3Axis r y)) (e3.symm (z, p)) = 0 := by
          have hae : (fun p : ℝ × ℝ =>
              (ball3 R).indicator (fun y => ENNReal.ofReal (1 / dist3Axis r y)) (e3.symm (z, p)))
              =ᵐ[volume] (fun _ => (0 : ENNReal)) := by
            have hsub : {p : ℝ × ℝ | e3.symm (z, p) ∈ ball3 R} ⊆ {(0, 0)} := by
              intro ⟨u, v⟩ hp
              simp only [mem_ofPred_eq, ball3, e3_symm_apply] at hp
              have hz2 : R ^ 2 ≤ z ^ 2 := by
                have := not_lt.mp hz
                nlinarith [sq_abs z, abs_nonneg z, hR, this]
              have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
              have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
              simp [hu, hv]
            have hmeas0 : volume {p : ℝ × ℝ | e3.symm (z, p) ∈ ball3 R} = 0 :=
              measure_mono_null hsub (measure_singleton _)
            rw [Filter.EventuallyEq, ae_iff]
            refine measure_mono_null (fun p hp => ?_) hmeas0
            by_contra hnot
            exact hp (indicator_of_notMem (show e3.symm (z, p) ∉ ball3 R from hnot) _)
          rw [lintegral_congr_ae hae, lintegral_zero]
        rw [hzero]
        exact bot_le
    · rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · refine Measurable.aemeasurable ?_
    have h1 : Measurable (fun y : Fin 3 → ℝ => ENNReal.ofReal (1 / dist3Axis r y)) := by
      unfold dist3Axis; fun_prop
    exact (h1.indicator (measurableSet_ball3 R)).comp e3.symm.measurable

private lemma integrableOn_inv_dist3Pt {R : ℝ} (hR : 0 < R) (x : Pt) :
    IntegrableOn (fun y : Fin 3 → ℝ => 1 / dist3Pt x y) (ball3 R) volume := by
  obtain ⟨Q, hQ1, hQ2, hdet, hball, hdist⟩ := exists_ortho_to_axis R x
  have hmp := ortho3_measurePreserving Q hQ1 hQ2 hdet
  have hmeas_axis : AEStronglyMeasurable (fun y : Fin 3 → ℝ => 1 / dist3Axis (rr x) y)
      (volume.restrict (ball3 R)) := by
    have : Measurable (fun y : Fin 3 → ℝ => 1 / dist3Axis (rr x) y) := by unfold dist3Axis; fun_prop
    exact this.aestronglyMeasurable
  have hint_axis : IntegrableOn (fun y : Fin 3 → ℝ => 1 / dist3Axis (rr x) y) (ball3 R) volume := by
    refine ⟨hmeas_axis, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by unfold dist3Axis; positivity)]
    exact lintegral_inv_dist3Axis_lt_top hR (rr x)
  have hmeas_pt : AEStronglyMeasurable (fun y : Fin 3 → ℝ => 1 / dist3Pt x y)
      (volume.restrict (ball3 R)) := by
    have : Measurable (fun y : Fin 3 → ℝ => 1 / dist3Pt x y) := by unfold dist3Pt; fun_prop
    exact this.aestronglyMeasurable
  have hcomp_eq : (ball3 R).indicator (fun y => 1 / dist3Pt x y) ∘ ortho3Equiv Q hQ1 hQ2
      = (ball3 R).indicator (fun y => 1 / dist3Axis (rr x) y) := by
    ext y
    change (ball3 R).indicator (fun y => 1 / dist3Pt x y) (Q.mulVec y)
      = (ball3 R).indicator (fun y => 1 / dist3Axis (rr x) y) y
    by_cases hy : y ∈ ball3 R
    · simp only [indicator_of_mem hy, indicator_of_mem ((hball y).mpr hy), hdist y]
    · simp only [indicator_of_notMem hy, indicator_of_notMem (mt (hball y).mp hy)]
  rw [← integrable_indicator_iff (measurableSet_ball3 R)] at hint_axis ⊢
  rw [← hmp.integrable_comp_emb (ortho3Equiv Q hQ1 hQ2).measurableEmbedding]
  rwa [hcomp_eq]

private lemma isCompact_ball3 (R : ℝ) : IsCompact (ball3 R) := by
  have hclosed : IsClosed (ball3 R) := isClosed_le (by fun_prop) continuous_const
  have hsub : ball3 R ⊆ Metric.closedBall (0 : Fin 3 → ℝ) |R| := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
    intro i
    simp only [ball3, mem_ofPred_eq] at hy
    rw [Real.norm_eq_abs]
    have hsq : y i ^ 2 ≤ |R| ^ 2 := by
      have hi : y i ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
        fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
      rw [sq_abs]
      linarith
    nlinarith [sq_abs (y i), abs_nonneg (y i), abs_nonneg R]
  exact (isCompact_closedBall (0 : Fin 3 → ℝ) |R|).of_isClosed_subset hclosed hsub

private lemma integrableOn_radial_ball3 {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (x : Pt) :
    IntegrableOn (fun y : Fin 3 → ℝ => ψ (dist3Pt x y) / dist3Pt x y) (ball3 R) volume := by
  have hcont : Continuous (fun y : Fin 3 → ℝ => |ψ (dist3Pt x y)|) :=
    continuous_abs.comp (hψ.comp (by unfold dist3Pt; fun_prop))
  have hne : (ball3 R).Nonempty := ⟨0, by simp [ball3]; positivity⟩
  obtain ⟨y₀, _, hmax⟩ := (isCompact_ball3 R).exists_isMaxOn hne hcont.continuousOn
  set M := |ψ (dist3Pt x y₀)|
  refine ((integrableOn_inv_dist3Pt hR x).const_mul M).mono' ?_ ?_
  · have : Measurable (fun y : Fin 3 → ℝ => ψ (dist3Pt x y) / dist3Pt x y) :=
      (hψ.measurable.comp (by unfold dist3Pt; fun_prop)).div (by unfold dist3Pt; fun_prop)
    exact this.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_ball3 R)] with y hy
    have hd_nonneg : 0 ≤ dist3Pt x y := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hd_nonneg, mul_one_div]
    exact div_le_div_of_nonneg_right (hmax hy) hd_nonneg

private lemma integral_radial_ball3_eq {R : ℝ} (hR : 0 < R) {ψ Ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hΨ : ∀ s, HasDerivAt Ψ (ψ s) s) (x : Pt) :
    ∫ y in ball3 R, ψ (dist3Pt x y) / dist3Pt x y
      = 2 * Real.pi * ∫ z in (-R)..R,
          (Ψ (Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x)) - Ψ |z - rr x|) := by
  set r := rr x
  obtain ⟨Q, hQ1, hQ2, hdet, hball, hdist⟩ := exists_ortho_to_axis R x
  have hmpQ := ortho3_measurePreserving Q hQ1 hQ2 hdet
  have hrot : ∫ y in ball3 R, ψ (dist3Pt x y) / dist3Pt x y
      = ∫ y in ball3 R, ψ (dist3Axis r y) / dist3Axis r y := by
    rw [← integral_indicator (measurableSet_ball3 R), ← integral_indicator (measurableSet_ball3 R)]
    rw [← hmpQ.integral_comp' (g := (ball3 R).indicator (fun y => ψ (dist3Pt x y) / dist3Pt x y))]
    congr 1; ext y
    rw [ortho3Equiv_apply]
    by_cases hy : y ∈ ball3 R
    · simp only [indicator_of_mem hy, indicator_of_mem ((hball y).mpr hy), hdist y, r]
    · simp only [indicator_of_notMem hy, indicator_of_notMem (mt (hball y).mp hy)]
  rw [hrot]
  have hint_pt := integrableOn_radial_ball3 hR hψ x
  have hint_axis : Integrable ((ball3 R).indicator (fun y : Fin 3 → ℝ => ψ (dist3Axis r y) / dist3Axis r y)) volume := by
    rw [← integrable_indicator_iff (measurableSet_ball3 R)] at hint_pt
    have hcomp := hmpQ.integrable_comp_of_integrable hint_pt
    refine hcomp.congr (ae_of_all _ fun y => ?_)
    change (ball3 R).indicator (fun y => ψ (dist3Pt x y) / dist3Pt x y) (Q.mulVec y)
      = (ball3 R).indicator (fun y => ψ (dist3Axis r y) / dist3Axis r y) y
    by_cases hy : y ∈ ball3 R
    · simp only [indicator_of_mem hy, indicator_of_mem ((hball y).mpr hy), hdist y, r]
    · simp only [indicator_of_notMem hy, indicator_of_notMem (mt (hball y).mp hy)]
  have hmp3 := measurePreserving_e3.symm
  have hint_prod : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (ball3 R).indicator (fun y => ψ (dist3Axis r y) / dist3Axis r y) (e3.symm q)) volume :=
    hmp3.integrable_comp_of_integrable hint_axis
  rw [← integral_indicator (measurableSet_ball3 R), ← hmp3.integral_comp',
      Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner_out : ∀ z : ℝ, R < |z| →
      (∫ p : ℝ × ℝ, (ball3 R).indicator (fun y => ψ (dist3Axis r y) / dist3Axis r y) (e3.symm (z, p))) = 0 := by
    intro z hz
    have hzero : ∀ p : ℝ × ℝ,
        (ball3 R).indicator (fun y => ψ (dist3Axis r y) / dist3Axis r y) (e3.symm (z, p)) = 0 := by
      intro ⟨u, v⟩
      apply indicator_of_notMem
      simp only [ball3, mem_ofPred_eq, e3_symm_apply, not_le]
      have hz2 : R ^ 2 < z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z, hR, hz]
      nlinarith [sq_nonneg u, sq_nonneg v]
    simp [hzero]
  have hinner_in : ∀ z ∈ Ioo (-R) R,
      (∫ p : ℝ × ℝ, (ball3 R).indicator (fun y => ψ (dist3Axis r y) / dist3Axis r y) (e3.symm (z, p)))
      = 2 * Real.pi * (Ψ (Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)) - Ψ |z - r|) := by
    intro z hz
    have hpos : 0 < R ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
    set a := Real.sqrt (R ^ 2 - z ^ 2)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hpos
    have ha_sq : a ^ 2 = R ^ 2 - z ^ 2 := Real.sq_sqrt hpos.le
    rw [← integral_comp_polarCoord_symm]
    have hcongr : ∫ p in polarCoord.target,
        p.1 • (ball3 R).indicator (fun y => ψ (dist3Axis r y) / dist3Axis r y)
          (e3.symm (z, polarCoord.symm p))
        = ∫ p in (Ioc (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi),
          p.1 * ψ (Real.sqrt (p.1 ^ 2 + (z - r) ^ 2)) / Real.sqrt (p.1 ^ 2 + (z - r) ^ 2) := by
      rw [← integral_indicator polarCoord.open_target.measurableSet,
          ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
      congr 1; ext ⟨ρ, θ⟩
      by_cases ht : (ρ, θ) ∈ polarCoord.target
      · have hρ_pos : 0 < ρ := ht.1
        have hθ_mem : θ ∈ Ioo (-Real.pi) Real.pi := ht.2
        have hxy_sq : (polarCoord.symm (ρ, θ)).1 ^ 2 + (polarCoord.symm (ρ, θ)).2 ^ 2 = ρ ^ 2 := by
          simp only [polarCoord_symm_apply]
          have := Real.cos_sq_add_sin_sq θ
          nlinarith
        have he3_0 : e3.symm (z, polarCoord.symm (ρ, θ)) 0 = (polarCoord.symm (ρ, θ)).1 := rfl
        have he3_1 : e3.symm (z, polarCoord.symm (ρ, θ)) 1 = (polarCoord.symm (ρ, θ)).2 := rfl
        have he3_2 : e3.symm (z, polarCoord.symm (ρ, θ)) 2 = z := rfl
        have hball_iff : e3.symm (z, polarCoord.symm (ρ, θ)) ∈ ball3 R ↔ ρ ≤ a := by
          simp only [ball3, mem_ofPred_eq, he3_0, he3_1, he3_2, hxy_sq]
          constructor <;> intro hle <;> nlinarith [ha_sq, ha_pos, hρ_pos]
        rw [indicator_of_mem ht]
        by_cases hρa : ρ ≤ a
        · rw [indicator_of_mem (hball_iff.mpr hρa),
              indicator_of_mem (show (ρ, θ) ∈ Ioc 0 a ×ˢ Ioo (-Real.pi) Real.pi from ⟨⟨hρ_pos, hρa⟩, hθ_mem⟩)]
          have hd : dist3Axis r (e3.symm (z, polarCoord.symm (ρ, θ)))
              = Real.sqrt (ρ ^ 2 + (z - r) ^ 2) := by
            simp only [dist3Axis, he3_0, he3_1, he3_2, hxy_sq]
            congr 1; ring
          rw [hd, smul_eq_mul, mul_div_assoc]
        · rw [indicator_of_notMem (mt hball_iff.mp hρa), smul_zero,
              indicator_of_notMem (fun h : (ρ, θ) ∈ Ioc 0 a ×ˢ Ioo (-Real.pi) Real.pi => hρa h.1.2)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (fun h : (ρ, θ) ∈ Ioc 0 a ×ˢ Ioo (-Real.pi) Real.pi => ht ⟨h.1.1, h.2⟩)]
    rw [hcongr, Measure.volume_eq_prod]
    have hmul : (∫ p : ℝ × ℝ in Ioc (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * ψ (Real.sqrt (p.1 ^ 2 + (z - r) ^ 2)) / Real.sqrt (p.1 ^ 2 + (z - r) ^ 2) ∂volume.prod volume)
        = (∫ ρ in Ioc (0 : ℝ) a, ρ * ψ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2)) / Real.sqrt (ρ ^ 2 + (z - r) ^ 2))
          * (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      have := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (f := fun ρ => ρ * ψ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2)) / Real.sqrt (ρ ^ 2 + (z - r) ^ 2))
        (g := fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) a) (Ioo (-Real.pi) Real.pi)
      simpa only [mul_one] using this
    rw [hmul]
    have hθ_int : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    rw [hθ_int, mul_comm, ← intervalIntegral.integral_of_le ha_pos.le]
    congr 1
    have hrad_end : Real.sqrt (a ^ 2 + (z - r) ^ 2) = Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r) := by
      congr 1; linarith [ha_sq]
    by_cases hzr : z = r
    · subst hzr
      have hcongr_ρ : EqOn (fun ρ => ρ * ψ (Real.sqrt (ρ ^ 2 + (r - r) ^ 2)) / Real.sqrt (ρ ^ 2 + (r - r) ^ 2))
          ψ (Ioc 0 a) := by
        intro ρ hρ
        dsimp only
        have hsq : Real.sqrt (ρ ^ 2 + (r - r) ^ 2) = ρ := by
          rw [sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hρ.1.le]
        rw [hsq, mul_div_cancel_left₀ _ hρ.1.ne']
      have hcongr_int :
          (∫ ρ in (0 : ℝ)..a, ρ * ψ (Real.sqrt (ρ ^ 2 + (r - r) ^ 2)) / Real.sqrt (ρ ^ 2 + (r - r) ^ 2))
          = ∫ ρ in (0 : ℝ)..a, ψ ρ :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun ρ hρ =>
          hcongr_ρ (by rwa [Set.uIoc_of_le ha_pos.le] at hρ))
      rw [hcongr_int,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hΨ ρ) (hψ.intervalIntegrable 0 a)]
      have hsub : Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * r) = a := by
        rw [← hrad_end]; simp [Real.sqrt_sq ha_pos.le]
      rw [hsub, sub_self, abs_zero]
    · have hpos_c : 0 < (z - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hzr)
      have hcontΨ : Continuous Ψ := continuous_iff_continuousAt.mpr fun s => (hΨ s).continuousAt
      have hcont : ContinuousOn (fun ρ => Ψ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2))) (Icc 0 a) :=
        (hcontΨ.comp (by fun_prop)).continuousOn
      have hderiv : ∀ ρ ∈ Ioo 0 a, HasDerivAt (fun ρ => Ψ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2)))
          (ρ * ψ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2)) / Real.sqrt (ρ ^ 2 + (z - r) ^ 2)) ρ := by
        intro ρ _
        have hpos_sum : 0 < ρ ^ 2 + (z - r) ^ 2 := by positivity
        have h1 : HasDerivAt (fun ρ : ℝ => ρ ^ 2 + (z - r) ^ 2) (2 * ρ) ρ := by
          simpa using ((hasDerivAt_id ρ).pow 2).add_const ((z - r) ^ 2)
        have h2 := h1.sqrt hpos_sum.ne'
        have h3 : HasDerivAt (fun ρ => Ψ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2)))
            (ψ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2)) * (2 * ρ / (2 * Real.sqrt (ρ ^ 2 + (z - r) ^ 2)))) ρ :=
          (hΨ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2))).comp ρ h2
        have heq : ψ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2)) * (2 * ρ / (2 * Real.sqrt (ρ ^ 2 + (z - r) ^ 2)))
            = ρ * ψ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2)) / Real.sqrt (ρ ^ 2 + (z - r) ^ 2) := by
          have hsne : Real.sqrt (ρ ^ 2 + (z - r) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_sum).ne'
          field_simp [hsne]
        rwa [heq] at h3
      have hint_ρ : IntervalIntegrable
          (fun ρ => ρ * ψ (Real.sqrt (ρ ^ 2 + (z - r) ^ 2)) / Real.sqrt (ρ ^ 2 + (z - r) ^ 2))
          volume 0 a := by
        refine Continuous.intervalIntegrable ?_ 0 a
        refine Continuous.div (continuous_id.mul (hψ.comp (by fun_prop)))
          (by fun_prop) (fun ρ => (Real.sqrt_pos.mpr (by positivity)).ne')
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_pos.le hcont hderiv hint_ρ]
      rw [hrad_end, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  have hae_z : (fun z : ℝ => ∫ p : ℝ × ℝ,
      (ball3 R).indicator (fun y => ψ (dist3Axis r y) / dist3Axis r y) (e3.symm (z, p)))
      =ᵐ[volume]
      (Ioo (-R) R).indicator (fun z => 2 * Real.pi * (Ψ (Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)) - Ψ |z - r|)) := by
    have hnull : volume ({-R, R} : Set ℝ) = 0 :=
      Set.Finite.measure_zero (by simp) volume
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull
    by_contra hne_end
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne_end
    rcases lt_or_gt_of_ne hne_end.1 with hlt1 | hgt1
    · apply hz
      rw [indicator_of_notMem (fun h : z ∈ Ioo (-R) R => not_lt.mpr hlt1.le h.1)]
      exact hinner_out z (by rw [abs_of_neg (by linarith)]; linarith)
    · rcases lt_or_gt_of_ne hne_end.2 with hlt2 | hgt2
      · apply hz
        rw [indicator_of_mem (show z ∈ Ioo (-R) R from ⟨hgt1, hlt2⟩)]
        exact hinner_in z ⟨hgt1, hlt2⟩
      · apply hz
        rw [indicator_of_notMem (fun h : z ∈ Ioo (-R) R => not_lt.mpr hgt2.le h.2)]
        exact hinner_out z (by rw [abs_of_pos (by linarith)]; linarith)
  rw [integral_congr_ae hae_z, integral_indicator measurableSet_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul]

/-! ## 3. Newton's Shell Theorem (`EqBallPotIntegral`) -/

private lemma integral_abs_sub_ball {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    ∫ z in (-R)..R, |z - r| = if r ≤ R then R ^ 2 + r ^ 2 else 2 * R * r := by
  have hcont_abs : Continuous (fun z : ℝ => |z - r|) := by fun_prop
  split_ifs with hle
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := r)
        (hcont_abs.intervalIntegrable (-R) r) (hcont_abs.intervalIntegrable r R)]
    have h1 : ∫ z in (-R)..r, |z - r| = ∫ z in (-R)..r, (r - z) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le (by linarith)] at hz
      rw [abs_of_nonpos (by linarith [hz.2]), neg_sub]
    have h2 : ∫ z in r..R, |z - r| = ∫ z in r..R, (z - r) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hle] at hz
      rw [abs_of_nonneg (by linarith [hz.1])]
    rw [h1, h2]
    have i1 : ∫ z in (-R)..r, (r - z) = (r + R) ^ 2 / 2 := by
      have hd : ∀ z ∈ Set.uIcc (-R) r, HasDerivAt (fun z => r * z - z ^ 2 / 2) (r - z) z := by
        intro z _
        have h : HasDerivAt (fun z => r * z - z ^ 2 / 2) (r * 1 - 2 * z ^ (2 - 1) * 1 / 2) z :=
          ((hasDerivAt_id z).const_mul r).sub (((hasDerivAt_id z).pow 2).div_const 2)
        have heq : r * 1 - 2 * z ^ (2 - 1) * 1 / 2 = r - z := by ring
        rwa [heq] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun z : ℝ => r - z).intervalIntegrable (-R) r)]
      ring
    have i2 : ∫ z in r..R, (z - r) = (R - r) ^ 2 / 2 := by
      have hd : ∀ z ∈ Set.uIcc r R, HasDerivAt (fun z => z ^ 2 / 2 - r * z) (z - r) z := by
        intro z _
        have h : HasDerivAt (fun z => z ^ 2 / 2 - r * z) (2 * z ^ (2 - 1) * 1 / 2 - r * 1) z :=
          (((hasDerivAt_id z).pow 2).div_const 2).sub ((hasDerivAt_id z).const_mul r)
        have heq : 2 * z ^ (2 - 1) * 1 / 2 - r * 1 = z - r := by ring
        rwa [heq] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun z : ℝ => z - r).intervalIntegrable r R)]
      ring
    rw [i1, i2]; ring
  · have hgt : R < r := not_le.mp hle
    have h1 : ∫ z in (-R)..R, |z - r| = ∫ z in (-R)..R, (r - z) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le (by linarith)] at hz
      rw [abs_of_nonpos (by linarith [hz.2]), neg_sub]
    rw [h1]
    have hd : ∀ z ∈ Set.uIcc (-R) R, HasDerivAt (fun z => r * z - z ^ 2 / 2) (r - z) z := by
      intro z _
      have h : HasDerivAt (fun z => r * z - z ^ 2 / 2) (r * 1 - 2 * z ^ (2 - 1) * 1 / 2) z :=
        ((hasDerivAt_id z).const_mul r).sub (((hasDerivAt_id z).pow 2).div_const 2)
      have heq : r * 1 - 2 * z ^ (2 - 1) * 1 / 2 = r - z := by ring
      rwa [heq] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun z : ℝ => r - z).intervalIntegrable (-R) R)]
    ring

private lemma integral_sqrt_shell {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∫ z in (-R)..R, Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)
      = ((R + r) ^ 3 - |R - r| ^ 3) / (3 * r) := by
  let F : ℝ → ℝ := fun z => -(Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)) ^ 3 / (3 * r)
  have hcont : ContinuousOn F (Icc (-R) R) := by unfold F; fun_prop
  have hderiv : ∀ z ∈ Ioo (-R) R, HasDerivAt F (Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)) z := by
    intro z hz
    have hpos : 0 < R ^ 2 + r ^ 2 - 2 * z * r := by nlinarith [sq_nonneg (R - r), hz.2, hr]
    have hspos : 0 < Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r) := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun z : ℝ => R ^ 2 + r ^ 2 - 2 * z * r) (-(2 * r)) z := by
      have h : HasDerivAt (fun z : ℝ => R ^ 2 + r ^ 2 - 2 * z * r) (0 - 2 * 1 * r) z :=
        (hasDerivAt_const z (R ^ 2 + r ^ 2)).sub (((hasDerivAt_id z).const_mul 2).mul_const r)
      have heq : 0 - 2 * 1 * r = -(2 * r) := by ring
      rwa [heq] at h
    have h2 : HasDerivAt (fun z : ℝ => Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r))
        (-(2 * r) / (2 * Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r))) z :=
      h1.sqrt hpos.ne'
    have h3 : HasDerivAt F
        (-(3 * Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r) ^ (3 - 1)
          * (-(2 * r) / (2 * Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)))) / (3 * r)) z := by
      simpa [F] using ((h2.pow 3).neg).div_const (3 * r)
    have heq : -(3 * Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r) ^ (3 - 1)
          * (-(2 * r) / (2 * Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)))) / (3 * r)
        = Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r) := by
      have h31 : (3 : ℕ) - 1 = 2 := rfl
      rw [h31]
      field_simp [hspos.ne', hr.ne']
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun z => Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)) volume (-R) R :=
    (by fun_prop : Continuous fun z : ℝ => Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint]
  have htop : Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r) = |R - r| := by
    rw [show R ^ 2 + r ^ 2 - 2 * R * r = (R - r) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  have hbot : Real.sqrt (R ^ 2 + r ^ 2 - 2 * (-R) * r) = R + r := by
    rw [show R ^ 2 + r ^ 2 - 2 * (-R) * r = (R + r) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  simp only [F, htop, hbot]
  ring

private lemma newtonBallPot_eq_ballPot {C ρ₀ R : ℝ} (hR : 0 < R) (x : Pt) :
    newtonBallPot C ρ₀ R x = ballPot C ρ₀ R x := by
  unfold newtonBallPot
  have hψ : Continuous (fun _ : ℝ => ρ₀) := continuous_const
  have hΨ : ∀ s : ℝ, HasDerivAt (fun s => ρ₀ * s) ρ₀ s := fun s => by
    simpa using (hasDerivAt_id s).const_mul ρ₀
  rw [integral_radial_ball3_eq hR hψ hΨ x]
  set r := rr x
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hc1 : Continuous (fun z : ℝ => Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)) := by fun_prop
  have hc2 : Continuous (fun z : ℝ => |z - r|) := by fun_prop
  have hfactor : ∫ z in (-R)..R, (ρ₀ * Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r) - ρ₀ * |z - r|)
      = ρ₀ * ((∫ z in (-R)..R, Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)) - ∫ z in (-R)..R, |z - r|) := by
    have heq : (fun z => ρ₀ * Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r) - ρ₀ * |z - r|)
        = fun z => ρ₀ * (Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r) - |z - r|) := by ext z; ring
    rw [heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R)]
  rw [hfactor, integral_abs_sub_ball hR hr_nonneg]
  unfold ballPot
  change -C * (2 * Real.pi * (ρ₀ * ((∫ z in (-R)..R, Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r))
    - if r ≤ R then R ^ 2 + r ^ 2 else 2 * R * r)))
    = if r ≤ R then -C * (2 * Real.pi * ρ₀ * (R ^ 2 - r ^ 2 / 3))
      else -C * (4 * Real.pi / 3 * ρ₀ * R ^ 3 / r)
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
  · simp only [← hr0, hR.le, ↓reduceIte]
    have hsqrt : ∫ z in (-R)..R, Real.sqrt (R ^ 2 + 0 ^ 2 - 2 * z * 0) = 2 * R ^ 2 := by
      have heq : (fun z : ℝ => Real.sqrt (R ^ 2 + 0 ^ 2 - 2 * z * 0)) = fun _ => R := by
        ext z; simp [Real.sqrt_sq hR.le]
      rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hsqrt]; ring
  · rw [integral_sqrt_shell hR hrpos]
    by_cases hle : r ≤ R
    · simp only [hle, ↓reduceIte, abs_of_nonneg (by linarith : 0 ≤ R - r)]
      field_simp [hrpos.ne']
      ring
    · have hgt : R < r := not_le.mp hle
      simp only [hle, ↓reduceIte, abs_of_neg (by linarith : R - r < 0)]
      field_simp [hrpos.ne']
      ring

private lemma lap3_ballPot_inside {C ρ₀ R : ℝ} {x : Pt} (hx : rr x < R) :
    lap3 (ballPot C ρ₀ R) x = 4 * Real.pi * C * ρ₀ := by
  have hopen : IsOpen {z : Pt | rr z < R} := isOpen_lt continuous_rr continuous_const
  have hev : ballPot C ρ₀ R =ᶠ[𝓝 x] fun z => -C * (2 * Real.pi * ρ₀ * (R ^ 2 - (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 3)) := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    simp only [ballPot, hz.le, ↓reduceIte, rr_sq_sum]
  rw [lap3_congr_nhds hev]
  set k := 2 * Real.pi * C * ρ₀ / 3
  have hpoly : (fun z : Pt => -C * (2 * Real.pi * ρ₀ * (R ^ 2 - (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 3)))
      = fun z => -2 * Real.pi * C * ρ₀ * R ^ 2 + k * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
    ext z; dsimp [k]; ring
  rw [hpoly]
  have hpd2 : ∀ i : Fin 4, i ≠ 3 →
      pd2 (fun z : Pt => -2 * Real.pi * C * ρ₀ * R ^ 2 + k * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)) i i x = 2 * k := by
    intro i hi
    have hpd1 : ∀ w : Pt,
        pd (fun z : Pt => -2 * Real.pi * C * ρ₀ * R ^ 2 + k * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)) i w = 2 * k * w i := by
      intro w
      have hdiff : DifferentiableAt ℝ
          (fun z : Pt => -2 * Real.pi * C * ρ₀ * R ^ 2 + k * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)) w := by fun_prop
      have hd0 := (hasDerivAt_coord_line w i 0).pow 2
      have hd1 := (hasDerivAt_coord_line w i 1).pow 2
      have hd2 := (hasDerivAt_coord_line w i 2).pow 2
      have hline := (((hd0.add hd1).add hd2).const_mul k).const_add (-2 * Real.pi * C * ρ₀ * R ^ 2)
      rw [pd_eq_deriv_line hdiff (by simpa [zero_smul, add_zero] using hline)]
      fin_cases i <;> simp at hi ⊢ <;> ring
    rw [pd2, show pd (fun z : Pt => -2 * Real.pi * C * ρ₀ * R ^ 2 + k * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)) i
        = fun w => 2 * k * w i from funext hpd1]
    have hdiff : DifferentiableAt ℝ (fun w : Pt => 2 * k * w i) x := by fun_prop
    have hline := (hasDerivAt_coord_line x i i).const_mul (2 * k)
    rw [pd_eq_deriv_line hdiff (by simpa using hline)]
  unfold lap3
  rw [hpd2 0 (by decide), hpd2 1 (by decide), hpd2 2 (by decide)]
  dsimp [k]; ring

private lemma lap3_ballPot_outside {C ρ₀ R : ℝ} (hR : 0 < R) {x : Pt} (hx : R < rr x) :
    lap3 (ballPot C ρ₀ R) x = 0 := by
  have hrne : rr x ≠ 0 := (lt_trans hR hx).ne'
  have hopen : IsOpen {z : Pt | R < rr z} := isOpen_lt continuous_const continuous_rr
  set A := -C * (4 * Real.pi / 3 * ρ₀ * R ^ 3)
  have hev : ballPot C ρ₀ R =ᶠ[𝓝 x] fun z => A / rr z := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    simp only [ballPot, not_le.mpr hz, ↓reduceIte, A]
    ring
  rw [lap3_congr_nhds hev]
  have hwave := eqSphericalWave (fun _ => A) 1 x (Or.inl rfl) contDiff_const hrne
  have htime : pd2 (fun z : Pt => A / rr z) 3 3 x = 0 := by
    have hpd3 : ∀ w : Pt, rr w ≠ 0 → pd (fun z : Pt => A / rr z) 3 w = 0 := by
      intro w hw
      have h := pd_spherical (f := fun _ => A) contDiff_const 1 hw 3
      simpa using h
    have hopen0 : IsOpen {z : Pt | rr z ≠ 0} := isOpen_ne.preimage continuous_rr
    have hev0 : pd (fun z : Pt => A / rr z) 3 =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen0.mem_nhds hrne] with w hw
      exact hpd3 w hw
    rw [pd2, pd_congr_nhds hev0]
    simp [pd]
  unfold dalembert at hwave
  linarith

theorem eqBallPotIntegral : EqBallPotIntegral := by
  intro C ρ₀ R hR
  refine ⟨?_, fun x => newtonBallPot_eq_ballPot hR x, ?_, ?_⟩
  · intro x
    exact integrableOn_radial_ball3 hR continuous_const x
  · intro κ x hx
    have hfun : newtonBallPot (κ / (8 * Real.pi)) ρ₀ R = ballPot (κ / (8 * Real.pi)) ρ₀ R :=
      funext (newtonBallPot_eq_ballPot hR)
    rw [hfun, lap3_ballPot_inside hx]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  · intro κ x hx
    have hfun : newtonBallPot (κ / (8 * Real.pi)) ρ₀ R = ballPot (κ / (8 * Real.pi)) ρ₀ R :=
      funext (newtonBallPot_eq_ballPot hR)
    rw [hfun, lap3_ballPot_outside hR hx]

/-! ## 4. Kirchhoff 3D retarded potential integral (`EqRetardedBallPot`) -/

private lemma integral_G_shell {R r t : ℝ} {g G H K : ℝ → ℝ} (hR : 0 < R) (hr : 0 < r)
    (hG : ∀ u, HasDerivAt G (g u) u) (hH : ∀ u, HasDerivAt H (G u) u) (hK : ∀ u, HasDerivAt K (H u) u) :
    ∫ z in (-R)..R, G (t - Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r))
      = (1 / r) * (|R - r| * H (t - |R - r|) + K (t - |R - r|)
          - (R + r) * H (t - (R + r)) - K (t - (R + r))) := by
  let S : ℝ → ℝ := fun z => Real.sqrt (R ^ 2 + r ^ 2 - 2 * z * r)
  let F : ℝ → ℝ := fun z => (1 / r) * (S z * H (t - S z) + K (t - S z))
  have hcontG : Continuous G := continuous_iff_continuousAt.mpr fun u => (hG u).continuousAt
  have hcontH : Continuous H := continuous_iff_continuousAt.mpr fun u => (hH u).continuousAt
  have hcontK : Continuous K := continuous_iff_continuousAt.mpr fun u => (hK u).continuousAt
  have hcontS : Continuous S := by unfold S; fun_prop
  have hcontF : ContinuousOn F (Icc (-R) R) :=
    (continuous_const.mul ((hcontS.mul (hcontH.comp (continuous_const.sub hcontS))).add
      (hcontK.comp (continuous_const.sub hcontS)))).continuousOn
  have hderiv : ∀ z ∈ Ioo (-R) R, HasDerivAt F (G (t - S z)) z := by
    intro z hz
    have hpos : 0 < R ^ 2 + r ^ 2 - 2 * z * r := by nlinarith [sq_nonneg (R - r), hz.2, hr]
    have hSpos : 0 < S z := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun z : ℝ => R ^ 2 + r ^ 2 - 2 * z * r) (-(2 * r)) z := by
      have h : HasDerivAt (fun z : ℝ => R ^ 2 + r ^ 2 - 2 * z * r) (0 - 2 * 1 * r) z :=
        (hasDerivAt_const z (R ^ 2 + r ^ 2)).sub (((hasDerivAt_id z).const_mul 2).mul_const r)
      have heq : 0 - 2 * 1 * r = -(2 * r) := by ring
      rwa [heq] at h
    have hS : HasDerivAt S (-r / S z) z := by
      have h : HasDerivAt S (-(2 * r) / (2 * S z)) z := h1.sqrt hpos.ne'
      have heq : -(2 * r) / (2 * S z) = -r / S z := by field_simp [hSpos.ne']
      rwa [heq] at h
    have htS : HasDerivAt (fun z => t - S z) (r / S z) z := by
      have h : HasDerivAt (fun z => t - S z) (0 - (-r / S z)) z := (hasDerivAt_const z t).sub hS
      have heq : 0 - (-r / S z) = r / S z := by ring
      rwa [heq] at h
    have hH' : HasDerivAt (fun z => H (t - S z)) (G (t - S z) * (r / S z)) z :=
      (hH (t - S z)).comp z htS
    have hK' : HasDerivAt (fun z => K (t - S z)) (H (t - S z) * (r / S z)) z :=
      (hK (t - S z)).comp z htS
    have hF' : HasDerivAt F
        ((1 / r) * ((-r / S z) * H (t - S z) + S z * (G (t - S z) * (r / S z)) + H (t - S z) * (r / S z))) z :=
      ((hS.mul hH').add hK').const_mul (1 / r)
    have heq : (1 / r) * ((-r / S z) * H (t - S z) + S z * (G (t - S z) * (r / S z)) + H (t - S z) * (r / S z))
        = G (t - S z) := by
      field_simp [hSpos.ne', hr.ne']
      ring
    rwa [heq] at hF'
  have hint : IntervalIntegrable (fun z => G (t - S z)) volume (-R) R :=
    (hcontG.comp (continuous_const.sub hcontS)).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcontF hderiv hint]
  have htop : S R = |R - r| := by
    simp only [S, show R ^ 2 + r ^ 2 - 2 * R * r = (R - r) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  have hbot : S (-R) = R + r := by
    have hnonneg : 0 ≤ R + r := by linarith
    simp only [S, show R ^ 2 + r ^ 2 - 2 * (-R) * r = (R + r) ^ 2 by ring, Real.sqrt_sq hnonneg]
  simp only [F, htop, hbot]
  ring

private lemma integral_G_abs {R r t : ℝ} {g G H : ℝ → ℝ} (hR : 0 < R) (hr : 0 < r)
    (hG : ∀ u, HasDerivAt G (g u) u) (hH : ∀ u, HasDerivAt H (G u) u) :
    (R < r → ∫ z in (-R)..R, G (t - |z - r|) = H (t - r + R) - H (t - r - R))
    ∧ (r < R → ∫ z in (-R)..R, G (t - |z - r|) = 2 * H t - H (t - R - r) - H (t - R + r)) := by
  have hcontG : Continuous G := continuous_iff_continuousAt.mpr fun u => (hG u).continuousAt
  have hcont_plus : Continuous (fun z : ℝ => G (t - r + z)) :=
    hcontG.comp (continuous_const.add continuous_id)
  have hcont_minus : Continuous (fun z : ℝ => G (t + r - z)) :=
    hcontG.comp (continuous_const.sub continuous_id)
  have hd_plus : ∀ z : ℝ, HasDerivAt (fun z => H (t - r + z)) (G (t - r + z)) z := fun z => by
    have h : HasDerivAt (fun z => H (t - r + z)) (G (t - r + z) * 1) z :=
      (hH (t - r + z)).comp z ((hasDerivAt_id z).const_add (t - r))
    rwa [mul_one] at h
  have hd_minus : ∀ z : ℝ, HasDerivAt (fun z => -H (t + r - z)) (G (t + r - z)) z := fun z => by
    have h : HasDerivAt (fun z => -H (t + r - z)) (-(G (t + r - z) * (0 - 1))) z :=
      ((hH (t + r - z)).comp z ((hasDerivAt_const z (t + r)).sub (hasDerivAt_id z))).neg
    have heq : -(G (t + r - z) * (0 - 1)) = G (t + r - z) := by ring
    rwa [heq] at h
  constructor
  · intro hgt
    have heq : ∫ z in (-R)..R, G (t - |z - r|) = ∫ z in (-R)..R, G (t - r + z) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le (by linarith)] at hz
      rw [abs_of_nonpos (by linarith [hz.2])]; congr 1; ring
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd_plus z)
      (hcont_plus.intervalIntegrable (-R) R)]
    have e1 : t - r + -R = t - r - R := by ring
    rw [e1]
  · intro hlt
    have hcont_abs : Continuous (fun z : ℝ => G (t - |z - r|)) :=
      hcontG.comp (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := r)
      (hcont_abs.intervalIntegrable (-R) r) (hcont_abs.intervalIntegrable r R)]
    have h1 : ∫ z in (-R)..r, G (t - |z - r|) = ∫ z in (-R)..r, G (t - r + z) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le (by linarith)] at hz
      rw [abs_of_nonpos (by linarith [hz.2])]; congr 1; ring
    have h2 : ∫ z in r..R, G (t - |z - r|) = ∫ z in r..R, G (t + r - z) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hlt.le] at hz
      rw [abs_of_nonneg (by linarith [hz.1])]; congr 1; ring
    rw [h1, h2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd_plus z)
        (hcont_plus.intervalIntegrable (-R) r),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd_minus z)
        (hcont_minus.intervalIntegrable r R)]
    have e1 : t - r + r = t := by ring
    have e2 : t - r + -R = t - R - r := by ring
    have e3 : t + r - R = t - R + r := by ring
    have e4 : t + r - r = t := by ring
    rw [e1, e2, e3, e4]; ring

private lemma contDiff_two_of_derivs {g G H : ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ t, HasDerivAt G (g t) t) (hH : ∀ t, HasDerivAt H (G t) t) :
    ContDiff ℝ 2 H := by
  have h1 : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hG t).differentiableAt, by simpa [funext fun t => (hG t).deriv] using hg⟩
  have hH_deriv : deriv H = G := funext fun t => (hH t).deriv
  have h2eq : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h2eq, contDiff_succ_iff_deriv]
  exact ⟨fun t => (hH t).differentiableAt, by simp, by rw [hH_deriv]; exact h1⟩

private lemma contDiff_two_of_three_derivs {g G H K : ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ t, HasDerivAt G (g t) t) (hH : ∀ t, HasDerivAt H (G t) t) (hK : ∀ t, HasDerivAt K (H t) t) :
    ContDiff ℝ 2 K := by
  have hH2 := contDiff_two_of_derivs hg hG hH
  have hK_deriv : deriv K = H := funext fun t => (hK t).deriv
  have h2eq : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h2eq, contDiff_succ_iff_deriv]
  exact ⟨fun t => (hK t).differentiableAt, by simp, by rw [hK_deriv]; exact hH2.of_le (by norm_num)⟩

private lemma dalembert_add {u v : Pt → ℝ} {x : Pt}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    dalembert (fun z => u z + v z) x = dalembert u x + dalembert v x := by
  have hpd2 : ∀ c : Fin 4, pd2 (fun z => u z + v z) c c x = pd2 u c c x + pd2 v c c x := by
    intro c
    have hpd1 : pd (fun z => u z + v z) c =ᶠ[𝓝 x] fun z => pd u c z + pd v c z := by
      filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with z huz hvz
      have du := huz.differentiableAt (by norm_num)
      have dv := hvz.differentiableAt (by norm_num)
      have hfd : fderiv ℝ (fun w => u w + v w) z = fderiv ℝ u z + fderiv ℝ v z :=
        (du.hasFDerivAt.add dv.hasFDerivAt).fderiv
      simp only [pd, hfd]; rfl
    rw [pd2, pd_congr_nhds hpd1]
    have hdu : DifferentiableAt ℝ (pd u c) x := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single c (1 : ℝ))).contDiff.contDiffAt.comp x h1).differentiableAt (by norm_num)
    have hdv : DifferentiableAt ℝ (pd v c) x := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ v) x := hv.fderiv_right (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single c (1 : ℝ))).contDiff.contDiffAt.comp x h1).differentiableAt (by norm_num)
    have hfd : fderiv ℝ (fun w => pd u c w + pd v c w) x = fderiv ℝ (pd u c) x + fderiv ℝ (pd v c) x :=
      (hdu.hasFDerivAt.add hdv.hasFDerivAt).fderiv
    change (fderiv ℝ (fun w => pd u c w + pd v c w) x) (Pi.single c 1) = pd2 u c c x + pd2 v c c x
    rw [hfd]; rfl
  unfold dalembert lap3
  rw [hpd2 0, hpd2 1, hpd2 2, hpd2 3]
  ring

set_option maxHeartbeats 1000000 in
theorem eqRetardedBallPot : EqRetardedBallPot := by
  intro C R g G H K hR hg hG hH hK
  have hcontG : Continuous G := continuous_iff_continuousAt.mpr fun u => (hG u).continuousAt
  have hH2 : ContDiff ℝ 2 H := contDiff_two_of_derivs hg hG hH
  have hK2 : ContDiff ℝ 2 K := contDiff_two_of_three_derivs hg hG hH hK
  have hΨ_ret : ∀ (t d : ℝ), HasDerivAt (fun d => -G (t - d)) (g (t - d)) d := fun t d => by
    have h : HasDerivAt (fun d => -G (t - d)) (-(g (t - d) * (0 - 1))) d :=
      ((hG (t - d)).comp d ((hasDerivAt_const d t).sub (hasDerivAt_id d))).neg
    have heq : -(g (t - d) * (0 - 1)) = g (t - d) := by ring
    rwa [heq] at h
  have hout : ∀ (C' : ℝ) (x : Pt), R < rr x →
      retardedBallPot C' R g x =
        -C' * (2 * Real.pi / rr x) *
          (R * (H (x 3 - rr x + R) + H (x 3 - rr x - R))
            + K (x 3 - rr x - R) - K (x 3 - rr x + R)) := by
    intro C' x hx
    have hrpos : 0 < rr x := lt_trans hR hx
    unfold retardedBallPot
    have hψ : Continuous (fun d => g (x 3 - d)) := hg.comp (continuous_const.sub continuous_id)
    rw [integral_radial_ball3_eq hR hψ (hΨ_ret (x 3)) x]
    have hc1 : Continuous (fun z : ℝ => G (x 3 - |z - rr x|)) :=
      hcontG.comp (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))
    have hc2 : Continuous (fun z : ℝ => G (x 3 - Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x))) :=
      hcontG.comp (continuous_const.sub (by fun_prop))
    have hsub : ∫ z in (-R)..R, (-G (x 3 - Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x)) - -G (x 3 - |z - rr x|))
        = (∫ z in (-R)..R, G (x 3 - |z - rr x|)) - ∫ z in (-R)..R, G (x 3 - Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x)) := by
      have heq : (fun z => -G (x 3 - Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x)) - -G (x 3 - |z - rr x|))
          = fun z => G (x 3 - |z - rr x|) - G (x 3 - Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x)) := by
        ext z; ring
      rw [heq, intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R)]
    rw [hsub, (integral_G_abs hR hrpos hG hH).1 hx, integral_G_shell hR hrpos hG hH hK,
        abs_of_neg (by linarith : R - rr x < 0)]
    have e1 : x 3 - -(R - rr x) = x 3 - rr x + R := by ring
    have e2 : x 3 - (R + rr x) = x 3 - rr x - R := by ring
    rw [e1, e2]
    field_simp [hrpos.ne']
    ring
  have hin : ∀ (C' : ℝ) (x : Pt), 0 < rr x → rr x < R →
      retardedBallPot C' R g x =
        -C' * (4 * Real.pi * H (x 3) + (2 * Real.pi / rr x) *
          (R * (H (x 3 - R - rr x) - H (x 3 - R + rr x))
            + K (x 3 - R - rr x) - K (x 3 - R + rr x))) := by
    intro C' x hrpos hx
    unfold retardedBallPot
    have hψ : Continuous (fun d => g (x 3 - d)) := hg.comp (continuous_const.sub continuous_id)
    rw [integral_radial_ball3_eq hR hψ (hΨ_ret (x 3)) x]
    have hc1 : Continuous (fun z : ℝ => G (x 3 - |z - rr x|)) :=
      hcontG.comp (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))
    have hc2 : Continuous (fun z : ℝ => G (x 3 - Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x))) :=
      hcontG.comp (continuous_const.sub (by fun_prop))
    have hsub : ∫ z in (-R)..R, (-G (x 3 - Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x)) - -G (x 3 - |z - rr x|))
        = (∫ z in (-R)..R, G (x 3 - |z - rr x|)) - ∫ z in (-R)..R, G (x 3 - Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x)) := by
      have heq : (fun z => -G (x 3 - Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x)) - -G (x 3 - |z - rr x|))
          = fun z => G (x 3 - |z - rr x|) - G (x 3 - Real.sqrt (R ^ 2 + rr x ^ 2 - 2 * z * rr x)) := by
        ext z; ring
      rw [heq, intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R)]
    rw [hsub, (integral_G_abs hR hrpos hG hH).2 hx, integral_G_shell hR hrpos hG hH hK,
        abs_of_pos (by linarith : 0 < R - rr x)]
    have e1 : x 3 - (R - rr x) = x 3 - R + rr x := by ring
    have e2 : x 3 - (R + rr x) = x 3 - R - rr x := by ring
    rw [e1, e2]
    field_simp [hrpos.ne']
    ring
  refine ⟨?_, hout C, hin C, ?_, ?_⟩
  · intro x
    exact integrableOn_radial_ball3 hR (hg.comp (continuous_const.sub continuous_id)) x
  · intro x hx
    have hrne : rr x ≠ 0 := (lt_trans hR hx).ne'
    have hopen : IsOpen {z : Pt | R < rr z} := isOpen_lt continuous_const continuous_rr
    let fout : ℝ → ℝ := fun u => -(1 / 2) * (R * (H (u + R) + H (u - R)) + K (u - R) - K (u + R))
    have hfout : ContDiff ℝ 2 fout := by
      unfold fout
      exact contDiff_const.mul ((((contDiff_const.mul
        ((hH2.comp (contDiff_id.add contDiff_const)).add
         (hH2.comp (contDiff_id.sub contDiff_const)))).add
        (hK2.comp (contDiff_id.sub contDiff_const))).sub
        (hK2.comp (contDiff_id.add contDiff_const))))
    have hev : retardedBallPot (1 / (4 * Real.pi)) R g =ᶠ[𝓝 x]
        fun z => fout (z 3 + (-1) * rr z) / rr z := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      rw [hout _ z hz]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hrz : rr z ≠ 0 := (lt_trans hR hz).ne'
      simp only [fout, neg_one_mul, ← sub_eq_add_neg]
      field_simp [hpi, hrz]
      ring
    rw [dalembert_congr_nhds hev]
    exact eqSphericalWave fout (-1) x (Or.inr rfl) hfout hrne
  · intro x hrpos hx
    have hrne : rr x ≠ 0 := hrpos.ne'
    have hopen : IsOpen {z : Pt | 0 < rr z ∧ rr z < R} :=
      (isOpen_lt continuous_const continuous_rr).and (isOpen_lt continuous_rr continuous_const)
    let fminus : ℝ → ℝ := fun u => -(1 / 2) * (R * H (u - R) + K (u - R))
    let fplus : ℝ → ℝ := fun u => (1 / 2) * (R * H (u - R) + K (u - R))
    have hfminus : ContDiff ℝ 2 fminus :=
      contDiff_const.mul ((contDiff_const.mul (hH2.comp (contDiff_id.sub contDiff_const))).add
        (hK2.comp (contDiff_id.sub contDiff_const)))
    have hfplus : ContDiff ℝ 2 fplus :=
      contDiff_const.mul ((contDiff_const.mul (hH2.comp (contDiff_id.sub contDiff_const))).add
        (hK2.comp (contDiff_id.sub contDiff_const)))
    have hev : retardedBallPot (1 / (4 * Real.pi)) R g =ᶠ[𝓝 x]
        fun z => (-H (z 3)) + (fminus (z 3 + (-1) * rr z) / rr z + fplus (z 3 + 1 * rr z) / rr z) := by
      filter_upwards [hopen.mem_nhds ⟨hrpos, hx⟩] with z hz
      rw [hin _ z hz.1 hz.2]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hrz : rr z ≠ 0 := hz.1.ne'
      simp only [fminus, fplus, neg_one_mul, one_mul]
      have e1 : z 3 + -rr z - R = z 3 - R - rr z := by ring
      have e2 : z 3 + rr z - R = z 3 - R + rr z := by ring
      rw [e1, e2]
      field_simp [hpi, hrz]
      ring
    rw [dalembert_congr_nhds hev]
    have hrr_c2 : ContDiffAt ℝ 2 rr x := by
      have hsq_ne : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
        intro h0; apply hrne; simp [rr, h0]
      have hp : ContDiffAt ℝ 2 (fun z : Pt => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) x := by fun_prop
      exact hp.sqrt hsq_ne
    have hcoord3 : ContDiffAt ℝ 2 (fun z : Pt => z 3) x := by fun_prop
    have hc2_H : ContDiffAt ℝ 2 (fun z : Pt => -H (z 3)) x :=
      (hH2.contDiffAt.comp x hcoord3).neg
    have hc2_m : ContDiffAt ℝ 2 (fun z : Pt => fminus (z 3 + (-1) * rr z) / rr z) x :=
      (hfminus.contDiffAt.comp x (hcoord3.add (contDiffAt_const.mul hrr_c2))).div hrr_c2 hrne
    have hc2_p : ContDiffAt ℝ 2 (fun z : Pt => fplus (z 3 + 1 * rr z) / rr z) x :=
      (hfplus.contDiffAt.comp x (hcoord3.add (contDiffAt_const.mul hrr_c2))).div hrr_c2 hrne
    rw [dalembert_add hc2_H (hc2_m.add hc2_p), dalembert_add hc2_m hc2_p,
        eqSphericalWave fminus (-1) x (Or.inr rfl) hfminus hrne,
        eqSphericalWave fplus 1 x (Or.inl rfl) hfplus hrne, add_zero, add_zero]
    have hpd1_H : ∀ c : Fin 4, ∀ w : Pt, pd (fun z : Pt => -H (z 3)) c w =
        if c = 3 then -G (w 3) else 0 := by
      intro c w
      have hdiff : DifferentiableAt ℝ (fun z : Pt => -H (z 3)) w :=
        ((hH (w 3)).differentiableAt.comp w (differentiableAt_apply 3 w)).neg
      have h1 : HasDerivAt H (G ((w + (0 : ℝ) • (Pi.single c 1 : Pt)) 3))
          ((w + (0 : ℝ) • (Pi.single c 1 : Pt)) 3) := by
        simpa using hH (w 3)
      have hline : HasDerivAt (fun t : ℝ => -H ((w + t • (Pi.single c 1 : Pt)) 3))
          (-(G (w 3) * (if (3 : Fin 4) = c then 1 else 0))) 0 := by
        have hc := (h1.comp 0 (hasDerivAt_coord_line w c 3)).neg
        have hval : -(G ((w + (0 : ℝ) • (Pi.single c 1 : Pt)) 3) * (if (3 : Fin 4) = c then 1 else 0))
            = -(G (w 3) * (if (3 : Fin 4) = c then 1 else 0)) := by simp
        rw [hval] at hc
        exact hc
      rw [pd_eq_deriv_line hdiff hline]
      fin_cases c <;> simp
    have hpd2_H_space : ∀ i : Fin 4, i ≠ 3 → pd2 (fun z : Pt => -H (z 3)) i i x = 0 := by
      intro i hi
      rw [pd2, show pd (fun z : Pt => -H (z 3)) i = fun _ => 0 from funext fun w => by
        rw [hpd1_H i w, ite_eq_right_iff.mpr (fun h => absurd h hi)]]
      simp [pd]
    have hpd2_H_time : pd2 (fun z : Pt => -H (z 3)) 3 3 x = -g (x 3) := by
      rw [pd2, show pd (fun z : Pt => -H (z 3)) 3 = fun w => -G (w 3) from funext fun w => by
        rw [hpd1_H 3 w, ite_eq_left_iff.mpr (fun h => absurd rfl h)]]
      have hdiff : DifferentiableAt ℝ (fun w : Pt => -G (w 3)) x :=
        ((hG (x 3)).differentiableAt.comp x (differentiableAt_apply 3 x)).neg
      have h1 : HasDerivAt G (g ((x + (0 : ℝ) • (Pi.single 3 1 : Pt)) 3))
          ((x + (0 : ℝ) • (Pi.single 3 1 : Pt)) 3) := by
        simpa using hG (x 3)
      have hline : HasDerivAt (fun t : ℝ => -G ((x + t • (Pi.single 3 1 : Pt)) 3)) (-g (x 3)) 0 := by
        have hc := (h1.comp 0 (hasDerivAt_coord_line x 3 3)).neg
        have hval : -(g ((x + (0 : ℝ) • (Pi.single 3 1 : Pt)) 3) * (if (3 : Fin 4) = 3 then 1 else 0))
            = -g (x 3) := by simp
        rw [hval] at hc
        exact hc
      rw [pd_eq_deriv_line hdiff hline]
    unfold dalembert lap3
    rw [hpd2_H_space 0 (by decide), hpd2_H_space 1 (by decide), hpd2_H_space 2 (by decide), hpd2_H_time]
    ring

end Einstein1916.Grundlage
