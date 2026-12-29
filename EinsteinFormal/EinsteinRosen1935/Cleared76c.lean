import EinsteinFormal.EinsteinRosen1935.Statements76c
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Field equations without denominators: lemmas for legs 76c and 76d

`R*_μν` as a polynomial in the metric and its first two derivatives, `R* = g² R` where `g ≠ 0`, and the passage to points where `g = 0`.
-/

set_option autoImplicit false

namespace Einstein1935.EinsteinRosen

open Matrix Finset Filter Topology
open EinsteinFormal.Core

/-! ## 1. `R*` as a polynomial in the metric and its derivatives -/

/-- Names of the `g_μν` and of the `∂_c g_μν`. -/
abbrev J1 (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n)

noncomputable def jet1 {n : ℕ} (g : MetricField n) (z : Point n) : J1 n → ℝ :=
  Sum.elim (fun p => g z p.1 p.2) (fun p => pderiv (fun y => g y p.1 p.2.1) p.2.2 z)

def up {n : ℕ} : J1 n → JetIndex n := Sum.elim Sum.inl (fun p => Sum.inr (Sum.inl p))

def next {n : ℕ} (c : Fin n) : J1 n → JetIndex n :=
  Sum.elim (fun p => Sum.inr (Sum.inl (p.1, p.2, c))) (fun p => Sum.inr (Sum.inr (p.1, p.2.1, p.2.2, c)))

lemma jet_up {n : ℕ} (g : MetricField n) (x : Point n) : metricJet g x ∘ up = jet1 g x := by
  funext s; rcases s with s | s <;> rfl

lemma jet_next {n : ℕ} (g : MetricField n) (x : Point n) (c : Fin n) (s : J1 n) :
    metricJet g x (next c s) = pderiv (fun z => jet1 g z s) c x := by
  rcases s with s | s <;> rfl

lemma pderiv_mul' {n : ℕ} {f h : Point n → ℝ} {c : Fin n} {x : Point n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pderiv (fun z => f z * h z) c x = pderiv f c x * h x + f x * pderiv h c x := by
  have h := (hf.hasFDerivAt.fun_mul hh.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

lemma pderiv_add' {n : ℕ} {f h : Point n → ℝ} {c : Fin n} {x : Point n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pderiv (fun z => f z + h z) c x = pderiv f c x + pderiv h c x := by
  have h := (hf.hasFDerivAt.fun_add hh.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply]

/-- Chain rule for a polynomial in finitely many differentiable functions. -/
lemma eval_deriv {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (u : Point n → σ → ℝ) (x : Point n)
    (hu : ∀ s, DifferentiableAt ℝ (fun z => u z s) x) (p : MvPolynomial σ ℝ) :
    DifferentiableAt ℝ (fun z => MvPolynomial.eval (u z) p) x ∧
    ∀ c, pderiv (fun z => MvPolynomial.eval (u z) p) c x
      = ∑ s, MvPolynomial.eval (u x) (MvPolynomial.pderiv s p) * pderiv (fun z => u z s) c x := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pderiv_const]
  | add p q hp hq =>
    refine ⟨by simpa using hp.1.fun_add hq.1, fun c => ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [pderiv_add' hp.1 hq.1, hp.2 c, hq.2 c]
  | mul_X p s hp =>
    refine ⟨by simpa using hp.1.fun_mul (hu s), fun c => ?_⟩
    simp only [map_mul, MvPolynomial.eval_X]
    rw [pderiv_mul' hp.1 (hu s), hp.2 c]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply]
    have h1 : ∑ t, MvPolynomial.eval (u x) p * MvPolynomial.eval (u x) (if t = s then (1 : MvPolynomial σ ℝ) else 0)
        * pderiv (fun z => u z t) c x = MvPolynomial.eval (u x) p * pderiv (fun z => u z s) c x := by
      rw [Finset.sum_eq_single s] <;> simp +contextual
    have h2 : ∀ t : σ, (if s = t then (1 : MvPolynomial σ ℝ) else 0) = if t = s then 1 else 0 :=
      fun t => by simp only [eq_comm]
    simp only [h2]
    rw [h1, Finset.sum_mul, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring

lemma diff_pderiv {n : ℕ} {f : Point n → ℝ} {x : Point n} (hf : ContDiffAt ℝ 2 f x) (d : Fin n) :
    ContDiffAt ℝ 1 (pderiv f d) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact h.clm_apply contDiffAt_const

lemma diff_jet1 {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) (s : J1 n) :
    DifferentiableAt ℝ (fun z => jet1 g z s) x := by
  rcases s with s | s
  · exact (hg s.1 s.2).differentiableAt (by norm_num)
  · exact (diff_pderiv (hg s.1 s.2.1) s.2.2).differentiableAt (by norm_num)

noncomputable def GP (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (J1 n) ℝ) :=
  Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))

noncomputable def chrP {n : ℕ} (μ ν σ : Fin n) : MvPolynomial (J1 n) ℝ :=
  ∑ α : Fin n, (GP n).adjugate σ α * (MvPolynomial.C (1 / 2) * (MvPolynomial.X (Sum.inr (μ, α, ν))
    + MvPolynomial.X (Sum.inr (ν, α, μ)) - MvPolynomial.X (Sum.inr (μ, ν, α))))

lemma map_GP {n : ℕ} (g : MetricField n) (z : Point n) :
    (MvPolynomial.eval (jet1 g z)).mapMatrix (GP n) = g z := by
  ext i j; simp [GP, jet1]

lemma eval_det {n : ℕ} (g : MetricField n) (z : Point n) :
    MvPolynomial.eval (jet1 g z) (GP n).det = (g z).det := by
  rw [RingHom.map_det, map_GP]

lemma eval_chrP {n : ℕ} (g : MetricField n) (z : Point n) (μ ν σ : Fin n) :
    MvPolynomial.eval (jet1 g z) (chrP μ ν σ) = chrStar g μ ν σ z := by
  have ha : ∀ α, MvPolynomial.eval (jet1 g z) ((GP n).adjugate σ α) = (g z).adjugate σ α := by
    intro α
    have h := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval (jet1 g z)) (GP n)) σ) α
    rw [map_GP] at h
    simpa using h
  simp only [chrP, chrStar, map_sum, map_mul, ha, christoffel1, map_sub, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rfl

/-- The derivative `∂_c` of a polynomial in the `g_μν` and `∂g`. -/
noncomputable def dP {n : ℕ} (c : Fin n) (p : MvPolynomial (J1 n) ℝ) : MvPolynomial (JetIndex n) ℝ :=
  ∑ s, MvPolynomial.rename up (MvPolynomial.pderiv s p) * MvPolynomial.X (next c s)

lemma eval_dP {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) (c : Fin n)
    (p : MvPolynomial (J1 n) ℝ) :
    MvPolynomial.eval (metricJet g x) (dP c p) = pderiv (fun z => MvPolynomial.eval (jet1 g z) p) c x := by
  rw [(eval_deriv (jet1 g) x (diff_jet1 hg) p).2 c]
  simp only [dP, map_sum, map_mul, MvPolynomial.eval_rename, jet_up, MvPolynomial.eval_X, jet_next]

noncomputable def clP {n : ℕ} (p : MvPolynomial (J1 n) ℝ) (c : Fin n) : MvPolynomial (JetIndex n) ℝ :=
  MvPolynomial.rename up (GP n).det * dP c p - MvPolynomial.rename up p * dP c (GP n).det

noncomputable def ricP {n : ℕ} (μ ν : Fin n) : MvPolynomial (JetIndex n) ℝ :=
  ∑ ρ : Fin n, (-clP (chrP μ ν ρ) ρ + clP (chrP μ ρ ρ) ν
    + ∑ α : Fin n, MvPolynomial.rename up (chrP μ ρ α) * MvPolynomial.rename up (chrP α ν ρ)
    - ∑ α : Fin n, MvPolynomial.rename up (chrP μ ν α) * MvPolynomial.rename up (chrP α ρ ρ))

lemma eval_clP {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) (μ ν σ c : Fin n) :
    MvPolynomial.eval (metricJet g x) (clP (chrP μ ν σ) c) = clearedDeriv g (chrStar g μ ν σ) c x := by
  simp only [clP, clearedDeriv, map_sub, map_mul, MvPolynomial.eval_rename, jet_up, eval_dP hg, eval_det, eval_chrP]

lemma eval_ricP {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) (μ ν : Fin n) :
    ricciStar g x μ ν = MvPolynomial.eval (metricJet g x) (ricP μ ν) := by
  simp only [ricP, ricciStar, map_sum, map_sub, map_add, map_neg, map_mul, eval_clP hg, MvPolynomial.eval_rename, jet_up,
    eval_chrP]

/-! ## 2. `R* = g² R` where `g ≠ 0`, and the passage to points where `g = 0` -/

lemma diff_chrStar {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) (μ ν σ : Fin n) :
    DifferentiableAt ℝ (chrStar g μ ν σ) x := by
  have h := (eval_deriv (jet1 g) x (diff_jet1 hg) (chrP μ ν σ)).1
  simpa only [eval_chrP] using h

lemma diff_det {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) :
    DifferentiableAt ℝ (fun z => (g z).det) x := by
  have h := (eval_deriv (jet1 g) x (diff_jet1 hg) (GP n).det).1
  simpa only [eval_det] using h

lemma chr2_eq {n : ℕ} (g : MetricField n) (μ ν σ : Fin n) :
    christoffel2 g μ ν σ = fun z => ((g z).det)⁻¹ * chrStar g μ ν σ z := by
  funext z
  simp only [christoffel2, chrStar, invMetric, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

lemma pderiv_chr2 {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) (hd : (g x).det ≠ 0)
    (μ ν σ c : Fin n) :
    pderiv (christoffel2 g μ ν σ) c x = ((g x).det ^ 2)⁻¹ * clearedDeriv g (chrStar g μ ν σ) c x := by
  have hinv : HasFDerivAt (fun z => ((g z).det)⁻¹) (-((g x).det ^ 2)⁻¹ • fderiv ℝ (fun z => (g z).det) x) x :=
    (hasDerivAt_inv hd).comp_hasFDerivAt x (diff_det hg).hasFDerivAt
  rw [chr2_eq, pderiv_mul' hinv.differentiableAt (diff_chrStar hg μ ν σ)]
  have h1 : pderiv (fun z => ((g z).det)⁻¹) c x = -((g x).det ^ 2)⁻¹ * pderiv (fun z => (g z).det) c x := by
    simp only [pderiv, hinv.fderiv, _root_.smul_apply, smul_eq_mul]
  rw [h1]
  unfold clearedDeriv
  field_simp
  ring

lemma star_eq {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) (hd : (g x).det ≠ 0)
    (μ ν : Fin n) : ricciStar g x μ ν = (g x).det ^ 2 * ricci g x μ ν := by
  unfold ricciStar ricci riemann
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pderiv_chr2 hg hd, pderiv_chr2 hg hd]
  have hs : ∀ a b c d : Fin n → Fin n, ∀ e f : Fin n → Fin n,
      ∑ α, christoffel2 g (a α) (b α) (c α) x * christoffel2 g (d α) (e α) (f α) x
        = ((g x).det ^ 2)⁻¹ * ∑ α, chrStar g (a α) (b α) (c α) x * chrStar g (d α) (e α) (f α) x := by
    intro a b c d e f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [chr2_eq]
    field_simp
  rw [hs (fun _ => μ) (fun _ => ρ) (fun α => α) (fun α => α) (fun _ => ν) (fun _ => ρ),
    hs (fun _ => μ) (fun _ => ν) (fun α => α) (fun α => α) (fun _ => ρ) (fun _ => ρ)]
  field_simp

lemma cont_jet {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) :
    ContinuousAt (metricJet g) x := by
  refine continuousAt_pi.2 fun s => ?_
  rcases s with s | s | s
  · exact (hg s.1 s.2).continuousAt
  · exact (diff_pderiv (hg s.1 s.2.1) s.2.2).continuousAt
  · have h : ContDiffAt ℝ 0 (fderiv ℝ (pderiv (fun z => g z s.1 s.2.1) s.2.2.1)) x :=
      (diff_pderiv (hg s.1 s.2.1) s.2.2.1).fderiv_right (by norm_num)
    exact (h.clm_apply contDiffAt_const).continuousAt

lemma c2_near {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) : ∀ᶠ z in 𝓝 x, MetricC2At g z :=
  eventually_all.2 fun μ => eventually_all.2 fun ν => (hg μ ν).eventually (by simp)

lemma cont_ricciStar {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x) (μ ν : Fin n) :
    ContinuousAt (fun z => ricciStar g z μ ν) x := by
  have h : ContinuousAt (fun z => MvPolynomial.eval (metricJet g z) (ricP μ ν)) x :=
    (MvPolynomial.continuous_eval (ricP μ ν)).continuousAt.comp (cont_jet hg)
  exact h.congr ((c2_near hg).mono fun z hz => (eval_ricP hz μ ν).symm)

lemma star_zero {n : ℕ} {g : MetricField n} {x : Point n} (hg : MetricC2At g x)
    (hric : ∀ᶠ z in 𝓝 x, (g z).det ≠ 0 → ∀ μ ν : Fin n, ricci g z μ ν = 0) (hdet : ∃ᶠ z in 𝓝 x, (g z).det ≠ 0)
    (μ ν : Fin n) : ricciStar g x μ ν = 0 := by
  refine (isClosed_singleton (x := (0 : ℝ))).mem_of_frequently_of_tendsto ?_ (cont_ricciStar hg μ ν).tendsto
  refine (hdet.and_eventually (hric.and (c2_near hg))).mono fun z hz => ?_
  obtain ⟨hd, hr, hc⟩ := hz
  rw [Set.mem_singleton_iff, star_eq hc hd, hr hd, mul_zero]

/-! ## 3. Functions of one coordinate, and points outside `g = 0` -/

lemma pderiv_coord {f : ℝ → ℝ} {d : ℝ} (i c : Fin 4) (x : Point 4) (hf : HasDerivAt f d (x i)) :
    pderiv (fun z : Point 4 => f (z i)) c x = if c = i then d else 0 := by
  have h : HasFDerivAt (fun z : Point 4 => f (z i)) (d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x :=
    hf.comp_hasFDerivAt x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
  simp only [pderiv, h.fderiv, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply]
  by_cases hc : c = i
  · subst hc; simp
  · simp [hc, Ne.symm hc]

lemma dense_ne (i : Fin 4) : Dense {z : Point 4 | z i ≠ 0} :=
  (dense_compl_singleton (0 : ℝ)).preimage (isOpenMap_eval i)

lemma dense_sin : Dense {z : Point 4 | Real.sin (z 1) ≠ 0} := by
  have hc : {s : ℝ | Real.sin s = 0}.Countable := by
    have : {s : ℝ | Real.sin s = 0} = Set.range fun n : ℤ => (n : ℝ) * Real.pi := by
      ext s; simp [Real.sin_eq_zero_iff]
    rw [this]; exact Set.countable_range _
  exact (hc.dense_compl ℝ).preimage (isOpenMap_eval (1 : Fin 4))

end Einstein1935.EinsteinRosen
