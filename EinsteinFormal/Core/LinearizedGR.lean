import EinsteinFormal.Core.CoordinateGR

/-!
# Linearized General Relativity & Gauge Invariance (`EinsteinFormal.Core.LinearizedGR`)

Reusable linearized gravity package on 4D Minkowski spacetime (`minkowskiEinstein = diag(-1, -1, -1, 1)`):
* `traceRev`: trace-reversed metric perturbation `γ̄_{μν} = γ_{μν} − ½ η_{μν} (η^{αβ} γ_{αβ})`, proved to be an
  involution (`traceRev_involution`).
* `waveOp`: Lorentzian d'Alembertian `□ f = η^{αβ} ∂_α ∂_β f = ∂_t² f − Δ f`.
* `lorentzDiv`: de Donder / harmonic gauge divergence `η^{να} ∂_α γ̄_{μν}`.
* `gaugePert`: linearized diffeomorphism perturbation `δγ_{μν} = ∂_μ ξ_ν + ∂_ν ξ_μ`.
* `linRicci`, `linEinstein`: exact linearized Ricci and Einstein tensors.
* Main theorems:
  - `linRicci_gauge_zero` & `linEinstein_gauge_zero`: exact linearized diffeomorphism invariance of `R^{(1)}_{μν}`
    and `G^{(1)}_{μν}` for every `C³` gauge vector field `ξ`;
  - `linEinstein_harmonic`: under the harmonic gauge condition `lorentzDiv (traceRev γ) = 0`, the linearized
    Einstein tensor collapses to `−½ □ (traceRev γ)` (turning linearized GR directly into the 4D wave equation);
  - `lorentzDiv_gauge_shift`: `lorentzDiv (traceRev (γ + gaugePert ξ)) μ = lorentzDiv (traceRev γ) μ + □ ξ_μ`.
-/

namespace EinsteinFormal.Core

open Matrix Finset

/-- Constant Minkowski matrix `η = diag(-1, -1, -1, 1)` (self-inverse: `η⁻¹ = η`). -/
def eta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, -1, -1, 1]

theorem eta_symm (μ ν : Fin 4) : eta μ ν = eta ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [eta]

theorem eta_mul_self : eta * eta = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta, Matrix.mul_apply, Fin.sum_univ_four]

theorem eta_trace : ∑ α : Fin 4, ∑ β : Fin 4, eta α β * eta α β = 4 := by
  simp [eta, Fin.sum_univ_four]; norm_num

/-- Minkowski trace `η^{αβ} γ_{αβ}` of a metric perturbation `γ`. -/
def minkTrace (γ : MetricField 4) (x : Point 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, eta α β * γ x α β

/-- Trace-reversed perturbation `γ̄_{μν} = γ_{μν} − ½ η_{μν} (η^{αβ} γ_{αβ})`. -/
noncomputable def traceRev (γ : MetricField 4) : MetricField 4 :=
  fun x => Matrix.of fun μ ν => γ x μ ν - (1 / 2 : ℝ) * eta μ ν * minkTrace γ x

/-- Lorentzian wave operator (d'Alembertian) `□ f = Σ_{αβ} η^{αβ} ∂_α ∂_β f = ∂_t² f − Δ f`. -/
noncomputable def waveOp (f : Point 4 → ℝ) (x : Point 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, eta α β * pderiv2 f α β x

/-- De Donder / harmonic gauge divergence `∂^ν γ̄_{μν} = Σ_{να} η^{να} ∂_α γ̄_{μν}`. -/
noncomputable def lorentzDiv (γbar : MetricField 4) (μ : Fin 4) (x : Point 4) : ℝ :=
  ∑ ν : Fin 4, ∑ α : Fin 4, eta ν α * pderiv (fun z => γbar z μ ν) α x

/-- Linearized diffeomorphism (gauge transformation) `δγ_{μν} = ∂_μ ξ_ν + ∂_ν ξ_μ`. -/
noncomputable def gaugePert (ξ : Point 4 → Fin 4 → ℝ) : MetricField 4 :=
  fun x => Matrix.of fun μ ν => pderiv (fun z => ξ z ν) μ x + pderiv (fun z => ξ z μ) ν x

/-- Exact linearized Ricci tensor around Minkowski `η`:
`R^{(1)}_{μν} = ½ Σ_{αβ} η^{αβ} (∂_α ∂_μ γ_{βν} + ∂_α ∂_ν γ_{βμ} − ∂_α ∂_β γ_{μν} − ∂_μ ∂_ν γ_{αβ})`. -/
noncomputable def linRicci (γ : MetricField 4) (x : Point 4) (μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, eta α β *
    (pderiv2 (fun z => γ z β ν) μ α x + pderiv2 (fun z => γ z β μ) ν α x
      - pderiv2 (fun z => γ z μ ν) α β x - pderiv2 (fun z => γ z α β) μ ν x)

/-- Exact linearized Ricci scalar `R^{(1)} = Σ_{μν} η^{μν} R^{(1)}_{μν}`. -/
noncomputable def linRicciScalar (γ : MetricField 4) (x : Point 4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, eta μ ν * linRicci γ x μ ν

/-- Exact linearized Einstein tensor `G^{(1)}_{μν} = R^{(1)}_{μν} − ½ η_{μν} R^{(1)}`. -/
noncomputable def linEinstein (γ : MetricField 4) (x : Point 4) (μ ν : Fin 4) : ℝ :=
  linRicci γ x μ ν - (1 / 2 : ℝ) * eta μ ν * linRicciScalar γ x

/-! ## Trace-reversal involution -/

theorem minkTrace_traceRev (γ : MetricField 4) (x : Point 4) :
    minkTrace (traceRev γ) x = -minkTrace γ x := by
  unfold minkTrace traceRev
  simp only [Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  have hterm : ∑ α : Fin 4, ∑ β : Fin 4, eta α β * ((1 / 2 : ℝ) * eta α β * minkTrace γ x)
      = 2 * minkTrace γ x := by
    have hpull : ∀ α : Fin 4,
        ∑ β : Fin 4, eta α β * ((1 / 2 : ℝ) * eta α β * minkTrace γ x)
        = (1 / 2 : ℝ) * minkTrace γ x * ∑ β : Fin 4, eta α β * eta α β := by
      intro α; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
    simp_rw [hpull, ← Finset.mul_sum, eta_trace]
    ring
  rw [hterm]
  change minkTrace γ x - 2 * minkTrace γ x = -minkTrace γ x
  ring

theorem traceRev_involution (γ : MetricField 4) :
    traceRev (traceRev γ) = γ := by
  funext x
  ext μ ν
  simp only [traceRev, Matrix.of_apply, minkTrace_traceRev]
  ring

/-! ## Partial derivative linearity & Schwarz symmetry helpers -/

private lemma pderiv_add {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z + g z) c x = pderiv f c x + pderiv g c x := by
  have hfd : fderiv ℝ (fun z => f z + g z) x = fderiv ℝ f x + fderiv ℝ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  simp only [pderiv, hfd]; rfl

private lemma pderiv_sub {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z - g z) c x = pderiv f c x - pderiv g c x := by
  have hfd : fderiv ℝ (fun z => f z - g z) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  simp only [pderiv, hfd]; rfl

private lemma pderiv_const_mul {f : Point 4 → ℝ} {k : ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) :
    pderiv (fun z => k * f z) c x = k * pderiv f c x := by
  have hfd : fderiv ℝ (fun z => k * f z) x = k • fderiv ℝ f x :=
    (hf.hasFDerivAt.const_mul k).fderiv
  simp only [pderiv, hfd]; rfl

private lemma pderiv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Point 4 → ℝ) (c : Fin 4) (x : Point 4)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    pderiv (fun z => ∑ i ∈ s, f i z) c x = ∑ i ∈ s, pderiv (f i) c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderiv_const]
  | insert a t ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a t)
    have hft : DifferentiableAt ℝ (fun z => ∑ i ∈ t, f i z) x :=
      DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [pderiv_add hfa hft, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma contDiffAt_pderiv {f : Point 4 → ℝ} {n : ℕ} {c : Fin 4} {x : Point 4}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) : ContDiffAt ℝ n (pderiv f c) x := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single c (1 : ℝ))).contDiff.contDiffAt.comp x h1

private lemma pderiv2_comm {f : Point 4 → ℝ} {a b : Fin 4} {x : Point 4}
    (hf : ContDiffAt ℝ 2 f x) : pderiv2 f a b x = pderiv2 f b a x := by
  have hsym := (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single b (1 : ℝ)) (Pi.single a (1 : ℝ))
  have hlhs : pderiv2 f a b x = fderiv ℝ (fderiv ℝ f) x (Pi.single b 1) (Pi.single a 1) := by
    unfold pderiv2 pderiv
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))) ∘ fderiv ℝ f) x (Pi.single b 1) = _
    rw [hcomp]; rfl
  have hrhs : pderiv2 f b a x = fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    unfold pderiv2 pderiv
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))) ∘ fderiv ℝ f) x (Pi.single a 1) = _
    rw [hcomp]; rfl
  rw [hlhs, hrhs, hsym]

private lemma pderiv2_add {f g : Point 4 → ℝ} {a b : Fin 4} {x : Point 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    pderiv2 (fun z => f z + g z) a b x = pderiv2 f a b x + pderiv2 g a b x := by
  unfold pderiv2
  have hev : pderiv (fun z => f z + g z) a =ᶠ[nhds x] fun z => pderiv f a z + pderiv g a z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hgz
    exact pderiv_add (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num))
  rw [pderiv_congr_nhds hev]
  exact pderiv_add ((contDiffAt_pderiv (n := 1) hf).differentiableAt (by norm_num))
    ((contDiffAt_pderiv (n := 1) hg).differentiableAt (by norm_num))

private lemma pderiv2_sub {f g : Point 4 → ℝ} {a b : Fin 4} {x : Point 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    pderiv2 (fun z => f z - g z) a b x = pderiv2 f a b x - pderiv2 g a b x := by
  unfold pderiv2
  have hev : pderiv (fun z => f z - g z) a =ᶠ[nhds x] fun z => pderiv f a z - pderiv g a z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hgz
    exact pderiv_sub (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num))
  rw [pderiv_congr_nhds hev]
  exact pderiv_sub ((contDiffAt_pderiv (n := 1) hf).differentiableAt (by norm_num))
    ((contDiffAt_pderiv (n := 1) hg).differentiableAt (by norm_num))

private lemma pderiv2_const_mul {f : Point 4 → ℝ} {k : ℝ} {a b : Fin 4} {x : Point 4}
    (hf : ContDiffAt ℝ 2 f x) :
    pderiv2 (fun z => k * f z) a b x = k * pderiv2 f a b x := by
  unfold pderiv2
  have hev : pderiv (fun z => k * f z) a =ᶠ[nhds x] fun z => k * pderiv f a z := by
    filter_upwards [hf.eventually (by simp)] with z hfz
    exact pderiv_const_mul (hfz.differentiableAt (by norm_num))
  rw [pderiv_congr_nhds hev]
  exact pderiv_const_mul ((contDiffAt_pderiv (n := 1) hf).differentiableAt (by norm_num))

private lemma pderiv2_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Point 4 → ℝ) (a b : Fin 4) (x : Point 4)
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    pderiv2 (fun z => ∑ i ∈ s, f i z) a b x = ∑ i ∈ s, pderiv2 (f i) a b x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, pderiv2]
    rw [show pderiv (fun _ => (0 : ℝ)) a = fun _ => 0 from funext fun _ => pderiv_const 0 a _, pderiv_const]
  | insert i t hi ih =>
    have hfi : ContDiffAt ℝ 2 (f i) x := hf i (Finset.mem_insert_self i t)
    have hft : ContDiffAt ℝ 2 (fun z => ∑ j ∈ t, f j z) x :=
      ContDiffAt.sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [pderiv2_add hfi hft, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma pderiv3_comm_last {f : Point 4 → ℝ} {a b c : Fin 4} {x : Point 4}
    (hf : ContDiffAt ℝ 3 f x) :
    pderiv2 (pderiv f a) b c x = pderiv2 (pderiv f a) c b x :=
  pderiv2_comm (contDiffAt_pderiv (n := 2) hf)

private lemma pderiv3_comm_first {f : Point 4 → ℝ} {a b c : Fin 4} {x : Point 4}
    (hf : ContDiffAt ℝ 3 f x) :
    pderiv2 (pderiv f a) b c x = pderiv2 (pderiv f b) a c x := by
  unfold pderiv2
  apply pderiv_congr_nhds
  filter_upwards [hf.eventually (by simp)] with z hfz
  exact pderiv2_comm (hfz.of_le (by norm_num))

/-! ## Gauge invariance of linearized Ricci and Einstein tensors -/

theorem eta_mul_entry (a b : Fin 4) :
    ∑ c : Fin 4, eta a c * eta c b = if a = b then 1 else 0 := by
  have h := congr_fun (congr_fun eta_mul_self a) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Exact linearized diffeomorphism invariance: `R^{(1)}_{μν}(∂_μ ξ_ν + ∂_ν ξ_μ) = 0` for every `C³` `ξ`. -/
theorem linRicci_gauge_zero (ξ : Point 4 → Fin 4 → ℝ) (x : Point 4)
    (hξ : ∀ α : Fin 4, ContDiffAt ℝ 3 (fun z => ξ z α) x) (μ ν : Fin 4) :
    linRicci (gaugePert ξ) x μ ν = 0 := by
  unfold linRicci gaugePert
  have hc : ∀ a b : Fin 4, ContDiffAt ℝ 2 (pderiv (fun w => ξ w a) b) x :=
    fun a b => contDiffAt_pderiv (n := 2) (hξ a)
  have hterm : ∀ α β : Fin 4,
      pderiv2 (fun z => (Matrix.of fun μ ν => pderiv (fun w => ξ w ν) μ z + pderiv (fun w => ξ w μ) ν z) β ν) μ α x
      + pderiv2 (fun z => (Matrix.of fun μ ν => pderiv (fun w => ξ w ν) μ z + pderiv (fun w => ξ w μ) ν z) β μ) ν α x
      - pderiv2 (fun z => (Matrix.of fun μ ν => pderiv (fun w => ξ w ν) μ z + pderiv (fun w => ξ w μ) ν z) μ ν) α β x
      - pderiv2 (fun z => (Matrix.of fun μ ν => pderiv (fun w => ξ w ν) μ z + pderiv (fun w => ξ w μ) ν z) α β) μ ν x
      = pderiv2 (pderiv (fun w => ξ w β) α) μ ν x - pderiv2 (pderiv (fun w => ξ w α) β) μ ν x := by
    intro α β
    simp only [Matrix.of_apply]
    rw [pderiv2_add (hc ν β) (hc β ν), pderiv2_add (hc μ β) (hc β μ),
        pderiv2_add (hc ν μ) (hc μ ν), pderiv2_add (hc β α) (hc α β)]
    have e1 : pderiv2 (pderiv (fun w => ξ w ν) β) μ α x = pderiv2 (pderiv (fun w => ξ w ν) μ) α β x := by
      rw [pderiv3_comm_first (hξ ν), pderiv3_comm_last (hξ ν)]
    have e2 : pderiv2 (pderiv (fun w => ξ w μ) β) ν α x = pderiv2 (pderiv (fun w => ξ w μ) ν) α β x := by
      rw [pderiv3_comm_first (hξ μ), pderiv3_comm_last (hξ μ)]
    have e3 : pderiv2 (pderiv (fun w => ξ w β) ν) μ α x = pderiv2 (pderiv (fun w => ξ w β) α) μ ν x := by
      rw [pderiv3_comm_last (hξ β), pderiv3_comm_first (hξ β), pderiv3_comm_last (hξ β)]
    have e4 : pderiv2 (pderiv (fun w => ξ w β) μ) ν α x = pderiv2 (pderiv (fun w => ξ w β) α) μ ν x := by
      rw [pderiv3_comm_last (hξ β), pderiv3_comm_first (hξ β)]
    linarith
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  have hswap :
      ∑ α : Fin 4, ∑ β : Fin 4, eta α β * pderiv2 (pderiv (fun w => ξ w α) β) μ ν x
      = ∑ α : Fin 4, ∑ β : Fin 4, eta α β * pderiv2 (pderiv (fun w => ξ w β) α) μ ν x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [eta_symm β α]
  rw [hswap, sub_self, mul_zero]

/-- Exact linearized diffeomorphism invariance of the Einstein tensor: `G^{(1)}_{μν}(∂_μ ξ_ν + ∂_ν ξ_μ) = 0`. -/
theorem linEinstein_gauge_zero (ξ : Point 4 → Fin 4 → ℝ) (x : Point 4)
    (hξ : ∀ α : Fin 4, ContDiffAt ℝ 3 (fun z => ξ z α) x) (μ ν : Fin 4) :
    linEinstein (gaugePert ξ) x μ ν = 0 := by
  unfold linEinstein linRicciScalar
  simp [linRicci_gauge_zero ξ x hξ]

/-! ## Harmonic gauge reduction to the 4D wave equation -/

/-- Auxiliary identity: `linRicci γ x μ ν` decomposed into `lorentzDiv (traceRev γ)` and `waveOp`. -/
theorem linRicci_eq_harmonic_decomp (γ : MetricField 4) (x : Point 4)
    (hγ : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => γ z a b) x)
    (hsym : ∀ᶠ z in nhds x, ∀ a b, γ z a b = γ z b a) (μ ν : Fin 4) :
    linRicci γ x μ ν =
      (1 / 2 : ℝ) * (pderiv (lorentzDiv (traceRev γ) ν) μ x
        + pderiv (lorentzDiv (traceRev γ) μ) ν x
        - waveOp (fun z => traceRev γ z μ ν) x
        - (1 / 2 : ℝ) * eta μ ν * waveOp (minkTrace γ) x) := by
  have hT_c2 : ContDiffAt ℝ 2 (minkTrace γ) x := by
    unfold minkTrace
    exact ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => contDiffAt_const.mul (hγ α β)
  have hbar_c2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => traceRev γ z a b) x := fun a b => by
    unfold traceRev; simp only [Matrix.of_apply]
    exact (hγ a b).sub (contDiffAt_const.mul hT_c2)
  have hγ_eq : ∀ a b : Fin 4,
      (fun z => γ z a b) = fun z => traceRev γ z a b + ((1 / 2 : ℝ) * eta a b) * minkTrace γ z := by
    intro a b; funext z; simp only [traceRev, Matrix.of_apply]; ring
  have hdiv_pd : ∀ c d : Fin 4,
      pderiv (lorentzDiv (traceRev γ) c) d x =
      ∑ α : Fin 4, ∑ β : Fin 4, eta α β * pderiv2 (fun z => traceRev γ z β c) d α x := by
    intro c d
    unfold lorentzDiv
    have hev : (fun z => ∑ ν' : Fin 4, ∑ α : Fin 4, eta ν' α * pderiv (fun w => traceRev γ w c ν') α z)
        =ᶠ[nhds x] fun z => ∑ α : Fin 4, ∑ β : Fin 4, eta α β * pderiv (fun w => traceRev γ w β c) α z := by
      filter_upwards [hsym.eventually_nhds] with z hz
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [eta_symm β α]
      have hsym_bar : (fun w => traceRev γ w c β) =ᶠ[nhds z] fun w => traceRev γ w β c := by
        filter_upwards [hz] with w hw
        simp only [traceRev, Matrix.of_apply, hw c β, eta_symm c β]
      rw [pderiv_congr_nhds hsym_bar]
    rw [pderiv_congr_nhds hev]
    have hdiff_inner : ∀ α β : Fin 4,
        DifferentiableAt ℝ (fun z => eta α β * pderiv (fun w => traceRev γ w β c) α z) x := fun α β =>
      (contDiffAt_const.mul (contDiffAt_pderiv (n := 1) (hbar_c2 β c))).differentiableAt (by norm_num)
    rw [pderiv_finset_sum _ _ d x fun α _ => DifferentiableAt.fun_sum fun β _ => hdiff_inner α β]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv_finset_sum _ _ d x fun β _ => hdiff_inner α β]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv_const_mul ((contDiffAt_pderiv (n := 1) (hbar_c2 β c)).differentiableAt (by norm_num))]
    change eta α β * pderiv2 (fun w => traceRev γ w β c) α d x = _
    rw [pderiv2_comm (hbar_c2 β c)]
  have h1 : ∑ α : Fin 4, ∑ β : Fin 4, eta α β * pderiv2 (fun z => γ z β ν) μ α x
      = pderiv (lorentzDiv (traceRev γ) ν) μ x + (1 / 2 : ℝ) * pderiv2 (minkTrace γ) μ ν x := by
    have hrew : ∀ α β : Fin 4,
        eta α β * pderiv2 (fun z => γ z β ν) μ α x =
        eta α β * pderiv2 (fun z => traceRev γ z β ν) μ α x
        + ((1 / 2 : ℝ) * (eta α β * eta β ν)) * pderiv2 (minkTrace γ) μ α x := by
      intro α β
      rw [hγ_eq β ν, pderiv2_add (hbar_c2 β ν) (contDiffAt_const.mul hT_c2), pderiv2_const_mul hT_c2]
      ring
    simp_rw [hrew, Finset.sum_add_distrib]
    rw [← hdiv_pd ν μ]
    congr 1
    have hsumT : ∀ α : Fin 4,
        ∑ β : Fin 4, ((1 / 2 : ℝ) * (eta α β * eta β ν)) * pderiv2 (minkTrace γ) μ α x
        = (if α = ν then (1 / 2 : ℝ) * pderiv2 (minkTrace γ) μ α x else 0) := by
      intro α
      have hfactor : ∑ β : Fin 4, ((1 / 2 : ℝ) * (eta α β * eta β ν)) * pderiv2 (minkTrace γ) μ α x
          = (∑ β : Fin 4, eta α β * eta β ν) * ((1 / 2 : ℝ) * pderiv2 (minkTrace γ) μ α x) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ => by ring
      rw [hfactor, eta_mul_entry α ν]
      split_ifs <;> ring
    simp only [hsumT, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : ∑ α : Fin 4, ∑ β : Fin 4, eta α β * pderiv2 (fun z => γ z β μ) ν α x
      = pderiv (lorentzDiv (traceRev γ) μ) ν x + (1 / 2 : ℝ) * pderiv2 (minkTrace γ) ν μ x := by
    have hrew : ∀ α β : Fin 4,
        eta α β * pderiv2 (fun z => γ z β μ) ν α x =
        eta α β * pderiv2 (fun z => traceRev γ z β μ) ν α x
        + ((1 / 2 : ℝ) * (eta α β * eta β μ)) * pderiv2 (minkTrace γ) ν α x := by
      intro α β
      rw [hγ_eq β μ, pderiv2_add (hbar_c2 β μ) (contDiffAt_const.mul hT_c2), pderiv2_const_mul hT_c2]
      ring
    simp_rw [hrew, Finset.sum_add_distrib]
    rw [← hdiv_pd μ ν]
    congr 1
    have hsumT : ∀ α : Fin 4,
        ∑ β : Fin 4, ((1 / 2 : ℝ) * (eta α β * eta β μ)) * pderiv2 (minkTrace γ) ν α x
        = (if α = μ then (1 / 2 : ℝ) * pderiv2 (minkTrace γ) ν α x else 0) := by
      intro α
      have hfactor : ∑ β : Fin 4, ((1 / 2 : ℝ) * (eta α β * eta β μ)) * pderiv2 (minkTrace γ) ν α x
          = (∑ β : Fin 4, eta α β * eta β μ) * ((1 / 2 : ℝ) * pderiv2 (minkTrace γ) ν α x) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ => by ring
      rw [hfactor, eta_mul_entry α μ]
      split_ifs <;> ring
    simp only [hsumT, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h3 : ∑ α : Fin 4, ∑ β : Fin 4, eta α β * pderiv2 (fun z => γ z μ ν) α β x
      = waveOp (fun z => traceRev γ z μ ν) x + (1 / 2 : ℝ) * eta μ ν * waveOp (minkTrace γ) x := by
    have hrew : ∀ α β : Fin 4,
        eta α β * pderiv2 (fun z => γ z μ ν) α β x =
        eta α β * pderiv2 (fun z => traceRev γ z μ ν) α β x
        + ((1 / 2 : ℝ) * eta μ ν) * (eta α β * pderiv2 (minkTrace γ) α β x) := by
      intro α β
      rw [hγ_eq μ ν, pderiv2_add (hbar_c2 μ ν) (contDiffAt_const.mul hT_c2), pderiv2_const_mul hT_c2]
      ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have h4 : ∑ α : Fin 4, ∑ β : Fin 4, eta α β * pderiv2 (fun z => γ z α β) μ ν x
      = pderiv2 (minkTrace γ) μ ν x := by
    unfold minkTrace
    rw [pderiv2_finset_sum Finset.univ (fun α z => ∑ β : Fin 4, eta α β * γ z α β) μ ν x
          fun α _ => ContDiffAt.sum fun β _ => contDiffAt_const.mul (hγ α β)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv2_finset_sum Finset.univ (fun β z => eta α β * γ z α β) μ ν x
          fun β _ => contDiffAt_const.mul (hγ α β)]
    refine Finset.sum_congr rfl fun β _ => ?_
    exact (pderiv2_const_mul (hγ α β)).symm
  unfold linRicci
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, pderiv2_comm hT_c2]
  ring

/-- Exact harmonic-gauge wave reduction: for any `C²` symmetric perturbation `γ`, if `lorentzDiv (traceRev γ)`
vanishes on a neighborhood of `x`, then `G^{(1)}_{μν}(γ) = −½ □ (traceRev γ)_{μν}` at `x`. -/
theorem linEinstein_harmonic (γ : MetricField 4) (x : Point 4)
    (hγ : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => γ z a b) x)
    (hsym : ∀ᶠ z in nhds x, ∀ a b, γ z a b = γ z b a)
    (hharm : ∀ᶠ z in nhds x, ∀ μ : Fin 4, lorentzDiv (traceRev γ) μ z = 0) (μ ν : Fin 4) :
    linEinstein γ x μ ν = -(1 / 2 : ℝ) * waveOp (fun z => traceRev γ z μ ν) x := by
  have hpd_div_zero : ∀ a b : Fin 4, pderiv (lorentzDiv (traceRev γ) a) b x = 0 := by
    intro a b
    have hev : lorentzDiv (traceRev γ) a =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hharm] with z hz; exact hz a
    rw [pderiv_congr_nhds hev, pderiv_const]
  have hR : ∀ a b : Fin 4,
      linRicci γ x a b = -(1 / 2 : ℝ) * waveOp (fun z => traceRev γ z a b) x
        - (1 / 4 : ℝ) * eta a b * waveOp (minkTrace γ) x := by
    intro a b
    rw [linRicci_eq_harmonic_decomp γ x hγ hsym a b, hpd_div_zero b a, hpd_div_zero a b]
    ring
  have hbar_c2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => traceRev γ z a b) x := fun a b => by
    unfold traceRev; simp only [Matrix.of_apply]
    have hT_c2 : ContDiffAt ℝ 2 (minkTrace γ) x :=
      ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => contDiffAt_const.mul (hγ α β)
    exact (hγ a b).sub (contDiffAt_const.mul hT_c2)
  have hwave_tr : ∑ a : Fin 4, ∑ b : Fin 4, eta a b * waveOp (fun z => traceRev γ z a b) x
      = -waveOp (minkTrace γ) x := by
    have h1 : waveOp (minkTrace (traceRev γ)) x
        = ∑ a : Fin 4, ∑ b : Fin 4, eta a b * waveOp (fun z => traceRev γ z a b) x := by
      unfold waveOp minkTrace
      have hcomm : ∀ α β : Fin 4,
          eta α β * pderiv2 (fun z => ∑ a : Fin 4, ∑ b : Fin 4, eta a b * traceRev γ z a b) α β x
          = ∑ a : Fin 4, ∑ b : Fin 4, eta a b * (eta α β * pderiv2 (fun z => traceRev γ z a b) α β x) := by
        intro α β
        rw [pderiv2_finset_sum Finset.univ (fun a z => ∑ b : Fin 4, eta a b * traceRev γ z a b) α β x
              fun a _ => ContDiffAt.sum fun b _ => contDiffAt_const.mul (hbar_c2 a b)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [pderiv2_finset_sum Finset.univ (fun b z => eta a b * traceRev γ z a b) α β x
              fun b _ => contDiffAt_const.mul (hbar_c2 a b), Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [pderiv2_const_mul (hbar_c2 a b)]; ring
      simp_rw [hcomm]
      calc ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              eta a b * (eta α β * pderiv2 (fun z => traceRev γ z a b) α β x)
          = ∑ α : Fin 4, ∑ a : Fin 4, ∑ β : Fin 4, ∑ b : Fin 4,
              eta a b * (eta α β * pderiv2 (fun z => traceRev γ z a b) α β x) :=
            Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ b : Fin 4,
              eta a b * (eta α β * pderiv2 (fun z => traceRev γ z a b) α β x) :=
            Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ α : Fin 4, ∑ b : Fin 4, ∑ β : Fin 4,
              eta a b * (eta α β * pderiv2 (fun z => traceRev γ z a b) α β x) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              eta a b * (eta α β * pderiv2 (fun z => traceRev γ z a b) α β x) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ b : Fin 4, eta a b * ∑ α : Fin 4, ∑ β : Fin 4,
              eta α β * pderiv2 (fun z => traceRev γ z a b) α β x := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp_rw [← Finset.mul_sum]
    have h2 : minkTrace (traceRev γ) = fun z => (-1 : ℝ) * minkTrace γ z := by
      funext z; simp [minkTrace_traceRev]
    have hT_c2 : ContDiffAt ℝ 2 (minkTrace γ) x :=
      ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => contDiffAt_const.mul (hγ α β)
    rw [← h1, h2]
    unfold waveOp
    simp_rw [pderiv2_const_mul hT_c2]
    have : ∑ α : Fin 4, ∑ β : Fin 4, eta α β * ((-1 : ℝ) * pderiv2 (minkTrace γ) α β x)
        = -(∑ α : Fin 4, ∑ β : Fin 4, eta α β * pderiv2 (minkTrace γ) α β x) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun β _ => by ring
    exact this
  have hRscal : linRicciScalar γ x = -(1 / 2 : ℝ) * waveOp (minkTrace γ) x := by
    unfold linRicciScalar
    simp_rw [hR, mul_sub, Finset.sum_sub_distrib]
    have hA : ∑ a : Fin 4, ∑ b : Fin 4, eta a b * (-(1 / 2 : ℝ) * waveOp (fun z => traceRev γ z a b) x)
        = (1 / 2 : ℝ) * waveOp (minkTrace γ) x := by
      have : ∑ a : Fin 4, ∑ b : Fin 4, eta a b * (-(1 / 2 : ℝ) * waveOp (fun z => traceRev γ z a b) x)
          = -(1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, eta a b * waveOp (fun z => traceRev γ z a b) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [this, hwave_tr]; ring
    have hB : ∑ a : Fin 4, ∑ b : Fin 4, eta a b * ((1 / 4 : ℝ) * eta a b * waveOp (minkTrace γ) x)
        = waveOp (minkTrace γ) x := by
      have : ∑ a : Fin 4, ∑ b : Fin 4, eta a b * ((1 / 4 : ℝ) * eta a b * waveOp (minkTrace γ) x)
          = (1 / 4 : ℝ) * waveOp (minkTrace γ) x * ∑ a : Fin 4, ∑ b : Fin 4, eta a b * eta a b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [this, eta_trace]; ring
    rw [hA, hB]; ring
  unfold linEinstein
  rw [hR μ ν, hRscal]
  ring

/-! ## Harmonic gauge shift under a linearized diffeomorphism -/

set_option maxHeartbeats 1000000 in
/-- Shifting `γ ↦ γ + gaugePert ξ` shifts the de Donder divergence by `□ ξ_μ`:
`lorentzDiv (traceRev (γ + gaugePert ξ)) μ = lorentzDiv (traceRev γ) μ + □ ξ_μ`.
Thus enforcing harmonic gauge reduces to solving the 4D wave equation `□ ξ_μ = −lorentzDiv (traceRev γ) μ`. -/
theorem lorentzDiv_gauge_shift (γ : MetricField 4) (ξ : Point 4 → Fin 4 → ℝ) (x : Point 4)
    (hγ : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => γ z a b) x)
    (hξ : ∀ a : Fin 4, ContDiffAt ℝ 2 (fun z => ξ z a) x) (μ : Fin 4) :
    lorentzDiv (traceRev (fun z => γ z + gaugePert ξ z)) μ x =
      lorentzDiv (traceRev γ) μ x + waveOp (fun z => ξ z μ) x := by
  have hgp_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => gaugePert ξ z a b) x := fun a b => by
    unfold gaugePert; simp only [Matrix.of_apply]
    exact ((contDiffAt_pderiv (n := 1) (hξ b)).differentiableAt (by norm_num)).add
      ((contDiffAt_pderiv (n := 1) (hξ a)).differentiableAt (by norm_num))
  have htr_add : ∀ z, minkTrace (fun w => γ w + gaugePert ξ w) z
      = minkTrace γ z + minkTrace (gaugePert ξ) z := fun z => by
    unfold minkTrace
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hbar_add : ∀ a b z, traceRev (fun w => γ w + gaugePert ξ w) z a b
      = traceRev γ z a b + traceRev (gaugePert ξ) z a b := fun a b z => by
    unfold traceRev
    simp only [Matrix.of_apply, Matrix.add_apply, htr_add z]; ring
  have hT_diff : DifferentiableAt ℝ (minkTrace γ) x :=
    DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      (differentiableAt_const _).mul (hγ a b)
  have hTgp_diff : DifferentiableAt ℝ (minkTrace (gaugePert ξ)) x :=
    DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      (differentiableAt_const _).mul (hgp_diff a b)
  have hbar_diff : ∀ a b, DifferentiableAt ℝ (fun z => traceRev γ z a b) x := fun a b => by
    unfold traceRev; simp only [Matrix.of_apply]
    exact (hγ a b).sub ((differentiableAt_const _).mul hT_diff)
  have hbargp_diff : ∀ a b, DifferentiableAt ℝ (fun z => traceRev (gaugePert ξ) z a b) x := fun a b => by
    unfold traceRev; simp only [Matrix.of_apply]
    exact (hgp_diff a b).sub ((differentiableAt_const _).mul hTgp_diff)
  have hsplit : lorentzDiv (traceRev (fun z => γ z + gaugePert ξ z)) μ x
      = lorentzDiv (traceRev γ) μ x + lorentzDiv (traceRev (gaugePert ξ)) μ x := by
    unfold lorentzDiv
    have hstep : ∀ ν α : Fin 4,
        eta ν α * pderiv (fun z => traceRev (fun w => γ w + gaugePert ξ w) z μ ν) α x
        = eta ν α * pderiv (fun z => traceRev γ z μ ν) α x
        + eta ν α * pderiv (fun z => traceRev (gaugePert ξ) z μ ν) α x := by
      intro ν α
      have hfn : (fun z => traceRev (fun w => γ w + gaugePert ξ w) z μ ν)
          = fun z => traceRev γ z μ ν + traceRev (gaugePert ξ) z μ ν := funext fun z => hbar_add μ ν z
      rw [hfn, pderiv_add (hbar_diff μ ν) (hbargp_diff μ ν), mul_add]
    simp_rw [hstep, Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  -- Compute lorentzDiv (traceRev (gaugePert ξ)) μ x = waveOp (fun z => ξ z μ) x
  have htr_gp : ∀ z, minkTrace (gaugePert ξ) z
      = 2 * ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv (fun w => ξ w σ) ρ z := by
    intro z
    unfold minkTrace gaugePert
    simp only [Matrix.of_apply, mul_add, Finset.sum_add_distrib]
    have hsw : ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv (fun w => ξ w ρ) σ z
        = ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv (fun w => ξ w σ) ρ z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by rw [eta_symm σ ρ]
    rw [hsw]; ring
  have hdiv_gp : ∀ ν α : Fin 4,
      pderiv (fun z => traceRev (gaugePert ξ) z μ ν) α x
      = pderiv2 (fun w => ξ w ν) μ α x + pderiv2 (fun w => ξ w μ) ν α x
        - eta μ ν * ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv2 (fun w => ξ w σ) ρ α x := by
    intro ν α
    have hfn : (fun z => traceRev (gaugePert ξ) z μ ν) =
        fun z => (pderiv (fun w => ξ w ν) μ z + pderiv (fun w => ξ w μ) ν z)
          - eta μ ν * ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv (fun w => ξ w σ) ρ z := by
      funext z; unfold traceRev; simp only [Matrix.of_apply, htr_gp z]; unfold gaugePert; simp only [Matrix.of_apply]; ring
    rw [hfn]
    have hd1 : DifferentiableAt ℝ (pderiv (fun w => ξ w ν) μ) x :=
      (contDiffAt_pderiv (n := 1) (hξ ν)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (pderiv (fun w => ξ w μ) ν) x :=
      (contDiffAt_pderiv (n := 1) (hξ μ)).differentiableAt (by norm_num)
    have hdsum : DifferentiableAt ℝ (fun z => ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv (fun w => ξ w σ) ρ z) x :=
      DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
        (differentiableAt_const _).mul ((contDiffAt_pderiv (n := 1) (hξ σ)).differentiableAt (by norm_num))
    rw [pderiv_sub (hd1.fun_add hd2) (hdsum.const_mul (eta μ ν)), pderiv_add hd1 hd2,
        pderiv_const_mul hdsum]
    congr 1
    congr 1
    rw [pderiv_finset_sum Finset.univ (fun ρ z => ∑ σ : Fin 4, eta ρ σ * pderiv (fun w => ξ w σ) ρ z) α x
          fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
            (differentiableAt_const _).mul ((contDiffAt_pderiv (n := 1) (hξ σ)).differentiableAt (by norm_num))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv_finset_sum Finset.univ (fun σ z => eta ρ σ * pderiv (fun w => ξ w σ) ρ z) α x
          fun σ _ => (differentiableAt_const _).mul ((contDiffAt_pderiv (n := 1) (hξ σ)).differentiableAt (by norm_num))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pderiv_const_mul ((contDiffAt_pderiv (n := 1) (hξ σ)).differentiableAt (by norm_num))]
    rfl
  unfold lorentzDiv
  simp_rw [hdiv_gp, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hT3 :
      ∑ ν : Fin 4, ∑ α : Fin 4, eta ν α * (eta μ ν * ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv2 (fun w => ξ w σ) ρ α x)
      = ∑ ν : Fin 4, ∑ α : Fin 4, eta ν α * pderiv2 (fun w => ξ w ν) μ α x := by
    rw [Finset.sum_comm]
    have hstep : ∀ α : Fin 4,
        ∑ ν : Fin 4, eta ν α * (eta μ ν * ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv2 (fun w => ξ w σ) ρ α x)
        = (if μ = α then ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv2 (fun w => ξ w σ) ρ α x else 0) := by
      intro α
      have hf : ∑ ν : Fin 4, eta ν α * (eta μ ν * ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv2 (fun w => ξ w σ) ρ α x)
          = (∑ ν : Fin 4, eta μ ν * eta ν α) * ∑ ρ : Fin 4, ∑ σ : Fin 4, eta ρ σ * pderiv2 (fun w => ξ w σ) ρ α x := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hf, eta_mul_entry μ α]
      split_ifs <;> ring
    simp only [hstep, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [eta_symm ρ σ, pderiv2_comm (hξ σ)]
  rw [hT3]
  unfold waveOp
  ring

end EinsteinFormal.Core
