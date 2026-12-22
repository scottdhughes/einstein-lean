import EinsteinFormal.WeylPenrose1963.Statements78
import EinsteinFormal.Schwarzschild1916.Proofs61
import EinsteinFormal.FLRW1935.Proofs74
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Proofs for Weyl (1918) Conformal Tensor & Penrose (1963–1965) Conformal Infinity, leg 78

Proves all three statements of `EinsteinFormal.WeylPenrose1963.Statements78`:
* `eqWeylTensorSymmetriesAndTraceFree`
* `eqWeylFLRWFlatAndSchwarzschildTidal`
* `eqPenroseConformalCompactification`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1963.WeylPenrose

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild
open Einstein1922.Friedmann (gFLRW)
open Einstein1935.FLRW

/-! ## 1. Common helpers -/

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma diff_coord4 (f : ℝ → ℝ) (i : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    DifferentiableAt ℝ (fun z : Point 4 => f (z i)) x :=
  hf.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt

private lemma pderiv_coord4 (f : ℝ → ℝ) (i c : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    pderiv (fun z : Point 4 => f (z i)) c x = if c = i then deriv f (x i) else 0 := by
  let pr : Point 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hcomp : HasFDerivAt (fun z : Point 4 => f (z i)) ((deriv f (x i)) • pr) x := by
    have h1 : HasFDerivAt (fun z : Point 4 => f (z i))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (x i))).comp pr) x :=
      hf.hasDerivAt.hasFDerivAt.comp x pr.hasFDerivAt
    convert h1 using 1
    ext v; change deriv f (x i) * v i = v i * deriv f (x i); ring
  simp only [pderiv, hcomp.fderiv, _root_.smul_apply, smul_eq_mul, pr,
    ContinuousLinearMap.proj_apply, Pi.single_apply]
  by_cases h : c = i
  · subst h; simp
  · have hne : i ≠ c := fun heq => h heq.symm
    simp [h, hne]

private lemma pderiv_mul4 {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z * g z) c x = pderiv f c x * g x + f x * pderiv g c x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

private lemma pderiv_congr_nhds {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (h : f =ᶠ[𝓝 x] g) : pderiv f c x = pderiv g c x := by
  unfold pderiv; rw [h.fderiv_eq]

private lemma diffAt_deriv_of_contDiff2 {f : ℝ → ℝ} {t : ℝ} (hf2 : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) t :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : DifferentiableAt ℝ (fun s => fderiv ℝ f s 1) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t hfd
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hf2.eventually (by simp)] with s hs
  exact (hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt.deriv

/-! ## 2. General 4D Weyl tensor skew-symmetry, trace-freeness, and Ricci-flat reduction -/

private lemma riemann_skew_last (g : MetricField 4) (x : Point 4) (lam σ μ ν : Fin 4) :
    riemann g x lam σ μ ν = -(riemann g x lam σ ν μ) := by
  unfold riemann; ring

theorem eqWeylTensorSymmetriesAndTraceFree : EqWeylTensorSymmetriesAndTraceFree := by
  refine ⟨?_, ?_, ?_⟩
  · intro g x ρ σ μ ν
    have hr_skew : riemannLow g x ρ σ μ ν = -(riemannLow g x ρ σ ν μ) := by
      unfold riemannLow
      simp_rw [riemann_skew_last g x _ σ μ ν, mul_neg, Finset.sum_neg_distrib]
    unfold weylLow
    rw [hr_skew]
    ring
  · intro g x hgsym hdet hRsym
    have hmul_left : invMetric g x * g x = 1 := Matrix.nonsing_inv_mul (g x) hdet
    have hg_e : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hgsym b) a
    have hgI_sym : (invMetric g x)ᵀ = invMetric g x := by
      unfold invMetric
      rw [Matrix.transpose_nonsing_inv, hgsym]
    have hgI_e : ∀ a b : Fin 4, invMetric g x a b = invMetric g x b a := fun a b => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hgI_sym b) a
    have hcontract_r : ∀ ν a : Fin 4,
        (∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ a) = if ν = a then 1 else 0 := by
      intro ν a
      calc ∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ a
        _ = ∑ ρ : Fin 4, invMetric g x ν ρ * g x ρ a := by
          refine Finset.sum_congr rfl fun ρ _ => ?_; rw [hgI_e ρ ν]
        _ = (invMetric g x * g x) ν a := by simp [Matrix.mul_apply]
        _ = if ν = a then 1 else 0 := by rw [hmul_left]; simp [Matrix.one_apply]
    have hcontract_tr : (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * g x ρ ν) = 4 := by
      rw [Finset.sum_comm]
      calc ∑ ν : Fin 4, ∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ ν
        _ = ∑ ν : Fin 4, (if ν = ν then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun ν _ => hcontract_r ν ν
        _ = 4 := by simp
    have htr1 : ∀ σ μ : Fin 4,
        (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * weylLow g x ρ σ μ ν) = 0 := by
      intro σ μ
      have hriem : (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * riemannLow g x ρ σ μ ν) =
          ricci g x σ μ := by
        unfold riemannLow ricci
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        calc ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ lam : Fin 4,
              invMetric g x ρ ν * (g x ρ lam * riemann g x lam σ μ ν)
          _ = ∑ ν : Fin 4, ∑ lam : Fin 4,
                (∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ lam) * riemann g x lam σ μ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lam _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            ring
          _ = ∑ ν : Fin 4, riemann g x ν σ μ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            simp_rw [hcontract_r ν]
            simp
      have hterm1 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ μ * ricci g x σ ν)) =
            ricci g x σ μ := by
        rw [Finset.sum_comm]
        calc ∑ ν : Fin 4, ∑ ρ : Fin 4, invMetric g x ρ ν * (g x ρ μ * ricci g x σ ν)
          _ = ∑ ν : Fin 4, (∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ μ) * ricci g x σ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            ring
          _ = ∑ ν : Fin 4, (if ν = μ then 1 else 0) * ricci g x σ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_; rw [hcontract_r ν μ]
          _ = ricci g x σ μ := by simp
      have hterm2 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * ricci g x σ μ)) =
            4 * ricci g x σ μ := by
        calc ∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * ricci g x σ μ)
          _ = (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * g x ρ ν) * ricci g x σ μ := by
            simp_rw [← mul_assoc, ← Finset.sum_mul]
          _ = 4 * ricci g x σ μ := by rw [hcontract_tr]
      have hterm3 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x σ μ * ricci g x ρ ν)) =
            g x σ μ * ricciScalar g x := by
        unfold ricciScalar
        simp_rw [show ∀ ρ ν : Fin 4, invMetric g x ρ ν * (g x σ μ * ricci g x ρ ν) =
          g x σ μ * (invMetric g x ρ ν * ricci g x ρ ν) from fun _ _ => by ring]
        simp_rw [← Finset.mul_sum]
      have hterm4 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x σ ν * ricci g x ρ μ)) =
            ricci g x σ μ := by
        calc ∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x σ ν * ricci g x ρ μ)
          _ = ∑ ρ : Fin 4, (∑ ν : Fin 4, invMetric g x ν ρ * g x ν σ) * ricci g x ρ μ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [hgI_e ρ ν, hg_e σ ν]; ring
          _ = ∑ ρ : Fin 4, (if ρ = σ then 1 else 0) * ricci g x ρ μ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_; rw [hcontract_r ρ σ]
          _ = ricci g x σ μ := by simp
      have hterm5 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ μ * g x σ ν)) = g x σ μ := by
        rw [Finset.sum_comm]
        calc ∑ ν : Fin 4, ∑ ρ : Fin 4, invMetric g x ρ ν * (g x ρ μ * g x σ ν)
          _ = ∑ ν : Fin 4, (∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ μ) * g x σ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            ring
          _ = ∑ ν : Fin 4, (if ν = μ then 1 else 0) * g x σ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_; rw [hcontract_r ν μ]
          _ = g x σ μ := by simp
      have hterm6 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * g x σ μ)) = 4 * g x σ μ := by
        calc ∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * g x σ μ)
          _ = ∑ ρ : Fin 4, (∑ ν : Fin 4, invMetric g x ρ ν * g x ρ ν) * g x σ μ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => ?_; ring
          _ = (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * g x ρ ν) * g x σ μ := by
            rw [← Finset.sum_mul]
          _ = 4 * g x σ μ := by rw [hcontract_tr]
      have hsplit :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * weylLow g x ρ σ μ ν) =
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * riemannLow g x ρ σ μ ν) +
          (1 / 2 : ℝ) *
            ((∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ μ * ricci g x σ ν)) -
             (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * ricci g x σ μ)) -
             (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x σ μ * ricci g x ρ ν)) +
             (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x σ ν * ricci g x ρ μ))) -
          (ricciScalar g x / 6) *
            ((∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ μ * g x σ ν)) -
             (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * g x σ μ))) := by
        have hterm : ∀ (c : ℝ) (f : Fin 4 → Fin 4 → ℝ),
            (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (c * f ρ ν)) =
            c * ∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * f ρ ν := fun c f => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ν _ => by ring
        unfold weylLow
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hterm]
      rw [hsplit, hriem, hterm1, hterm2, hterm3, hterm4, hterm5, hterm6]
      ring
    refine ⟨htr1, ?_⟩
    intro σ ν
    have hneg :
        (∑ ρ : Fin 4, ∑ μ : Fin 4, invMetric g x ρ μ * weylLow g x ρ σ μ ν) =
        -(∑ ρ : Fin 4, ∑ μ : Fin 4, invMetric g x ρ μ * weylLow g x ρ σ ν μ) := by
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => ?_
      have hsk : weylLow g x ρ σ μ ν = -(weylLow g x ρ σ ν μ) := by
        have hr_skew : riemannLow g x ρ σ μ ν = -(riemannLow g x ρ σ ν μ) := by
          unfold riemannLow
          simp_rw [riemann_skew_last g x _ σ μ ν, mul_neg, Finset.sum_neg_distrib]
        unfold weylLow; rw [hr_skew]; ring
      rw [hsk, mul_neg]
    rw [hneg, htr1 σ ν, neg_zero]
  · intro g x hric
    have hscal : ricciScalar g x = 0 := by
      unfold ricciScalar
      simp only [hric, mul_zero, Finset.sum_const_zero]
    refine ⟨?_, ?_⟩
    · intro ρ σ μ ν
      unfold weylLow
      simp only [hric, hscal]
      ring
    · intro hgsym hdet
      have hmul_left : invMetric g x * g x = 1 := Matrix.nonsing_inv_mul (g x) hdet
      have hg_e : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hgsym b) a
      have hgI_sym : (invMetric g x)ᵀ = invMetric g x := by
        unfold invMetric
        rw [Matrix.transpose_nonsing_inv, hgsym]
      have hgI_e : ∀ a b : Fin 4, invMetric g x a b = invMetric g x b a := fun a b => by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hgI_sym b) a
      have hcontract_ap : ∀ a lam : Fin 4,
          (∑ p : Fin 4, invMetric g x a p * g x p lam) = if a = lam then 1 else 0 := by
        intro a lam
        calc ∑ p : Fin 4, invMetric g x a p * g x p lam
          _ = (invMetric g x * g x) a lam := by simp [Matrix.mul_apply]
          _ = if a = lam then 1 else 0 := by rw [hmul_left]; simp [Matrix.one_apply]
      have hweyl_eq : ∀ a b c d : Fin 4, weylLow g x a b c d = riemannLow g x a b c d := by
        intro a b c d; unfold weylLow; simp only [hric, hscal]; ring
      unfold weylSq kretschmann
      simp_rw [hweyl_eq]
      unfold riemannLow
      have hstep1 :
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
              invMetric g x a p * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                (∑ e : Fin 4, g x a e * riemann g x e b c d) *
                (∑ lam : Fin 4, g x p lam * riemann g x lam q r s)) =
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, ∑ e : Fin 4,
              g x a e * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                riemann g x e b c d * riemann g x a q r s) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        calc ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
              invMetric g x a p * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                (∑ e : Fin 4, g x a e * riemann g x e b c d) *
                (∑ lam : Fin 4, g x p lam * riemann g x lam q r s)
          _ = ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, ∑ p : Fin 4,
                invMetric g x a p * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                  (∑ e : Fin 4, g x a e * riemann g x e b c d) *
                  (∑ lam : Fin 4, g x p lam * riemann g x lam q r s) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
          _ = ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, ∑ e : Fin 4,
                g x a e * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                  riemann g x e b c d * riemann g x a q r s := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun s _ => ?_
            have hinner :
                (∑ p : Fin 4,
                  invMetric g x a p * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                    (∑ e : Fin 4, g x a e * riemann g x e b c d) *
                    (∑ lam : Fin 4, g x p lam * riemann g x lam q r s)) =
                (∑ e : Fin 4,
                  g x a e * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                    riemann g x e b c d) *
                (∑ lam : Fin 4, (∑ p : Fin 4, invMetric g x a p * g x p lam) * riemann g x lam q r s) := by
              have hL :
                  (∑ p : Fin 4,
                    invMetric g x a p * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                      (∑ e : Fin 4, g x a e * riemann g x e b c d) *
                      (∑ lam : Fin 4, g x p lam * riemann g x lam q r s)) =
                  ∑ p : Fin 4, ∑ e : Fin 4, ∑ lam : Fin 4,
                    invMetric g x a p * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                      (g x a e * riemann g x e b c d) * (g x p lam * riemann g x lam q r s) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                have hinner1 :
                    invMetric g x a p * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                      (∑ e : Fin 4, g x a e * riemann g x e b c d) =
                    ∑ e : Fin 4,
                      invMetric g x a p * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                        (g x a e * riemann g x e b c d) := Finset.mul_sum _ _ _
                rw [hinner1, Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.mul_sum]
              have hR :
                  (∑ e : Fin 4,
                    g x a e * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                      riemann g x e b c d) *
                  (∑ lam : Fin 4, (∑ p : Fin 4, invMetric g x a p * g x p lam) * riemann g x lam q r s) =
                  ∑ e : Fin 4, ∑ lam : Fin 4, ∑ p : Fin 4,
                    invMetric g x a p * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                      (g x a e * riemann g x e b c d) * (g x p lam * riemann g x lam q r s) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun lam _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun p _ => by ring
              rw [hL, hR, Finset.sum_comm]
              exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
            rw [hinner]
            simp_rw [hcontract_ap a]
            simp [Finset.sum_mul]
      rw [hstep1]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [show (∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, ∑ e : Fin 4,
            g x a e * invMetric g x b q * invMetric g x c r * invMetric g x d s *
              riemann g x e b c d * riemann g x a q r s) =
          ∑ e : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
            g x a e * invMetric g x b q * invMetric g x c r * invMetric g x d s *
              riemann g x e b c d * riemann g x a q r s by
        calc ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, ∑ e : Fin 4,
              g x a e * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                riemann g x e b c d * riemann g x a q r s
          _ = ∑ q : Fin 4, ∑ r : Fin 4, ∑ e : Fin 4, ∑ s : Fin 4,
                g x a e * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                  riemann g x e b c d * riemann g x a q r s :=
              Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
          _ = ∑ q : Fin 4, ∑ e : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
                g x a e * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                  riemann g x e b c d * riemann g x a q r s :=
              Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ e : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
                g x a e * invMetric g x b q * invMetric g x c r * invMetric g x d s *
                  riemann g x e b c d * riemann g x a q r s := Finset.sum_comm]

/-! ## 3. FLRW vanishing Weyl tensor and Schwarzschild Weyl component and scalar -/

private lemma isOpen_rwChart (k : ℝ) : IsOpen {x : Point 4 | rwChart k x} := by
  have h1 : IsOpen {x : Point 4 | x 0 ≠ 0} := isOpen_ne.preimage (continuous_apply 0)
  have h2 : IsOpen {x : Point 4 | 1 - k * x 0 ^ 2 ≠ 0} := isOpen_ne.preimage (by fun_prop)
  have h3 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 1))
  exact h1.inter (h2.inter h3)

private lemma invMetric_gRW_eq {k : ℝ} {a : ℝ → ℝ} {x : Point 4}
    (ha : a (x 3) ≠ 0) (hch : rwChart k x) :
    invMetric (gRW k a) x = gRWInv k a x := by
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  ext i j
  have hr : x 0 ≠ 0 := hch.1
  have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  induction i using fin4_cases <;> induction j using fin4_cases <;>
    simp [gRW, gRWInv, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.tail_cons, Fin.sum_univ_four] <;>
    field_simp [ha, hr, hf, hs]

private lemma pderiv_gRW_diag (k : ℝ) (a : ℝ → ℝ) (i c : Fin 4) (x : Point 4)
    (ha : DifferentiableAt ℝ a (x 3)) (hf : 1 - k * x 0 ^ 2 ≠ 0) :
    pderiv (fun z => gRW k a z i i) c x =
      if i = 0 then
        (if c = 0 then -(2 * k * x 0 * a (x 3) ^ 2 / (1 - k * x 0 ^ 2) ^ 2)
         else if c = 3 then -(2 * a (x 3) * deriv a (x 3) / (1 - k * x 0 ^ 2))
         else 0)
      else if i = 1 then
        (if c = 0 then -(2 * a (x 3) ^ 2 * x 0)
         else if c = 3 then -(2 * a (x 3) * deriv a (x 3) * x 0 ^ 2)
         else 0)
      else if i = 2 then
        (if c = 0 then -(2 * a (x 3) ^ 2 * x 0 * Real.sin (x 1) ^ 2)
         else if c = 1 then -(a (x 3) ^ 2 * x 0 ^ 2 * (2 * Real.sin (x 1) * Real.cos (x 1)))
         else if c = 3 then -(2 * a (x 3) * deriv a (x 3) * x 0 ^ 2 * Real.sin (x 1) ^ 2)
         else 0)
      else 0 := by
  have hd_a2 : HasDerivAt (fun t : ℝ => a t ^ 2) (2 * a (x 3) * deriv a (x 3)) (x 3) := by
    convert ha.hasDerivAt.fun_pow 2 using 1; ring
  have hd_r2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 0) (x 0) := by
    convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
  induction i using fin4_cases
  · have hfn : (fun z => gRW k a z 0 0) =
        fun z => -((fun w => a (w 3) ^ 2) z * (fun w => (1 - k * w 0 ^ 2)⁻¹) z) := by
      funext z; simp [gRW, div_eq_mul_inv]
    have hd_inv : HasDerivAt (fun r : ℝ => (1 - k * r ^ 2)⁻¹)
        (2 * k * x 0 / (1 - k * x 0 ^ 2) ^ 2) (x 0) := by
      have hinner : HasDerivAt (fun r : ℝ => 1 - k * r ^ 2) (-(2 * k * x 0)) (x 0) := by
        have h1 : HasDerivAt (fun r : ℝ => k * r ^ 2) (2 * k * x 0) (x 0) := by
          convert ((hasDerivAt_id' (x 0)).pow 2).const_mul k using 1; ring
        convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h1 using 1; ring
      convert hinner.inv hf using 1; ring
    rw [hfn, pderiv_neg,
      pderiv_mul4 (diff_coord4 _ 3 x hd_a2.differentiableAt) (diff_coord4 _ 0 x hd_inv.differentiableAt),
      pderiv_coord4 _ 3 c x hd_a2.differentiableAt, pderiv_coord4 _ 0 c x hd_inv.differentiableAt,
      hd_a2.deriv, hd_inv.deriv]
    induction c using fin4_cases <;> simp <;> ring
  · have hfn : (fun z => gRW k a z 1 1) =
        fun z => -((fun w => a (w 3) ^ 2) z * (fun w => w 0 ^ 2) z) := by
      funext z; simp [gRW]
    rw [hfn, pderiv_neg,
      pderiv_mul4 (diff_coord4 _ 3 x hd_a2.differentiableAt) (diff_coord4 _ 0 x hd_r2.differentiableAt),
      pderiv_coord4 _ 3 c x hd_a2.differentiableAt, pderiv_coord4 _ 0 c x hd_r2.differentiableAt,
      hd_a2.deriv, hd_r2.deriv]
    induction c using fin4_cases <;> simp <;> ring
  · have hfn : (fun z => gRW k a z 2 2) =
        fun z => (fun w => -((fun u => a (u 3) ^ 2) w * (fun u => u 0 ^ 2) w)) z *
          (fun w => Real.sin (w 1) ^ 2) z := by
      funext z; simp [gRW]
    have hd_g11_diff : DifferentiableAt ℝ
        (fun w : Point 4 => -((fun u : Point 4 => a (u 3) ^ 2) w * (fun u : Point 4 => u 0 ^ 2) w)) x :=
      ((diff_coord4 _ 3 x hd_a2.differentiableAt).mul (diff_coord4 _ 0 x hd_r2.differentiableAt)).neg
    have hd_s2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
      convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
    have hg11_pd : pderiv (fun w : Point 4 => -((fun u : Point 4 => a (u 3) ^ 2) w * (fun u : Point 4 => u 0 ^ 2) w)) c x =
        if c = 0 then -(2 * a (x 3) ^ 2 * x 0)
        else if c = 3 then -(2 * a (x 3) * deriv a (x 3) * x 0 ^ 2)
        else 0 := by
      rw [pderiv_neg,
        pderiv_mul4 (diff_coord4 _ 3 x hd_a2.differentiableAt) (diff_coord4 _ 0 x hd_r2.differentiableAt),
        pderiv_coord4 _ 3 c x hd_a2.differentiableAt, pderiv_coord4 _ 0 c x hd_r2.differentiableAt,
        hd_a2.deriv, hd_r2.deriv]
      induction c using fin4_cases <;> simp <;> ring
    rw [hfn, pderiv_mul4 hd_g11_diff (diff_coord4 _ 1 x hd_s2.differentiableAt),
      hg11_pd, pderiv_coord4 _ 1 c x hd_s2.differentiableAt, hd_s2.deriv]
    induction c using fin4_cases <;> simp <;> ring
  · have hfn : (fun z => gRW k a z 3 3) = fun _ => (1 : ℝ) := by
      funext z; simp [gRW]
    rw [hfn, pderiv_const]; simp

private lemma pderiv_gRW_off (k : ℝ) (a : ℝ → ℝ) {μ ν : Fin 4} (hne : μ ≠ ν) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gRW k a z μ ν) c x = 0 := by
  have hfn : (fun z => gRW k a z μ ν) = fun _ => (0 : ℝ) := by
    funext z; simp [gRW, Matrix.diagonal_apply_ne _ hne]
  rw [hfn, pderiv_const]

private noncomputable def rwChr (k : ℝ) (a : ℝ → ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  if σ = 0 ∧ μ = 0 ∧ ν = 0 then k * x 0 / (1 - k * x 0 ^ 2)
  else if σ = 0 ∧ μ = 1 ∧ ν = 1 then -(x 0 * (1 - k * x 0 ^ 2))
  else if σ = 0 ∧ μ = 2 ∧ ν = 2 then -(x 0 * (1 - k * x 0 ^ 2) * Real.sin (x 1) ^ 2)
  else if (σ = 0 ∧ ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0))) ∨
          (σ = 1 ∧ ((μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1))) ∨
          (σ = 2 ∧ ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2))) then deriv a (x 3) / a (x 3)
  else if (σ = 1 ∧ ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0))) ∨
          (σ = 2 ∧ ((μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0))) then (x 0)⁻¹
  else if σ = 1 ∧ μ = 2 ∧ ν = 2 then -(Real.sin (x 1) * Real.cos (x 1))
  else if σ = 2 ∧ ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) then Real.cos (x 1) / Real.sin (x 1)
  else if σ = 3 ∧ μ = 0 ∧ ν = 0 then a (x 3) * deriv a (x 3) / (1 - k * x 0 ^ 2)
  else if σ = 3 ∧ μ = 1 ∧ ν = 1 then a (x 3) * deriv a (x 3) * x 0 ^ 2
  else if σ = 3 ∧ μ = 2 ∧ ν = 2 then a (x 3) * deriv a (x 3) * x 0 ^ 2 * Real.sin (x 1) ^ 2
  else 0

private lemma christoffel2_gRW_eq' (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha_diff : DifferentiableAt ℝ a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (μ ν σ : Fin 4) :
    christoffel2 (gRW k a) μ ν σ x = rwChr k a μ ν σ x := by
  have hr : x 0 ≠ 0 := hch.1; have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1; have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  unfold christoffel2 christoffel1
  rw [invMetric_gRW_eq ha hch, Fin.sum_univ_four]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    (simp only [gRWInv, rwChr, Matrix.diagonal_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
       Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ne_eq, not_false_eq_true, reduceCtorEq,
       and_self, and_false, false_and, and_true, true_and, or_self, or_false, false_or, true_or, or_true,
       ite_true, ite_false,
       zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
       pderiv_gRW_diag k a _ _ x ha_diff hf,
       pderiv_gRW_off k a (by decide : (0 : Fin 4) ≠ 1) _ x,
       pderiv_gRW_off k a (by decide : (0 : Fin 4) ≠ 2) _ x,
       pderiv_gRW_off k a (by decide : (0 : Fin 4) ≠ 3) _ x,
       pderiv_gRW_off k a (by decide : (1 : Fin 4) ≠ 0) _ x,
       pderiv_gRW_off k a (by decide : (1 : Fin 4) ≠ 2) _ x,
       pderiv_gRW_off k a (by decide : (1 : Fin 4) ≠ 3) _ x,
       pderiv_gRW_off k a (by decide : (2 : Fin 4) ≠ 0) _ x,
       pderiv_gRW_off k a (by decide : (2 : Fin 4) ≠ 1) _ x,
       pderiv_gRW_off k a (by decide : (2 : Fin 4) ≠ 3) _ x,
       pderiv_gRW_off k a (by decide : (3 : Fin 4) ≠ 0) _ x,
       pderiv_gRW_off k a (by decide : (3 : Fin 4) ≠ 1) _ x,
       pderiv_gRW_off k a (by decide : (3 : Fin 4) ≠ 2) _ x];
     try (field_simp [ha, hr, hf, hs]; try ring1))

private lemma christoffel2_gRW_eventuallyEq' (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (μ ν σ : Fin 4) :
    christoffel2 (gRW k a) μ ν σ =ᶠ[𝓝 x] rwChr k a μ ν σ := by
  have h1 : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 a (z 3) :=
    (continuous_apply 3).continuousAt.eventually (ha2.eventually (by simp))
  have h2 : ∀ᶠ z in 𝓝 x, a (z 3) ≠ 0 :=
    ((ha2.continuousAt.comp (x := x) (continuous_apply 3).continuousAt).eventually_ne ha)
  have h3 : ∀ᶠ z in 𝓝 x, rwChart k z := (isOpen_rwChart k).mem_nhds hch
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  exact christoffel2_gRW_eq' k a z (hz1.differentiableAt (by norm_num)) hz2 hz3 μ ν σ

private noncomputable def pchrRW (k : ℝ) (a : ℝ → ℝ) (u v s c : Fin 4) (x : Point 4) : ℝ :=
  let r := x 0; let f := 1 - k * r ^ 2; let s1 := Real.sin (x 1); let c1 := Real.cos (x 1)
  let av := a (x 3); let ad := deriv a (x 3); let add := deriv (deriv a) (x 3)
  if s = 0 ∧ u = 0 ∧ v = 0 then (if c = 0 then k * (1 + k * r ^ 2) / f ^ 2 else 0)
  else if s = 0 ∧ u = 1 ∧ v = 1 then (if c = 0 then -(1 - 3 * k * r ^ 2) else 0)
  else if s = 0 ∧ u = 2 ∧ v = 2 then
    (if c = 0 then -(1 - 3 * k * r ^ 2) * s1 ^ 2 else if c = 1 then -2 * r * f * s1 * c1 else 0)
  else if (s = 0 ∧ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))) ∨
          (s = 1 ∧ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))) ∨
          (s = 2 ∧ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))) then
    (if c = 3 then (add * av - ad ^ 2) / av ^ 2 else 0)
  else if (s = 1 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
          (s = 2 ∧ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))) then
    (if c = 0 then -(r ^ 2)⁻¹ else 0)
  else if s = 1 ∧ u = 2 ∧ v = 2 then (if c = 1 then s1 ^ 2 - c1 ^ 2 else 0)
  else if s = 2 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) then (if c = 1 then -(1 / s1 ^ 2) else 0)
  else if s = 3 ∧ u = 0 ∧ v = 0 then
    (if c = 0 then 2 * k * r * av * ad / f ^ 2 else if c = 3 then (ad ^ 2 + av * add) / f else 0)
  else if s = 3 ∧ u = 1 ∧ v = 1 then
    (if c = 0 then 2 * r * av * ad else if c = 3 then (ad ^ 2 + av * add) * r ^ 2 else 0)
  else if s = 3 ∧ u = 2 ∧ v = 2 then
    (if c = 0 then 2 * r * av * ad * s1 ^ 2
     else if c = 1 then 2 * av * ad * r ^ 2 * s1 * c1
     else if c = 3 then (ad ^ 2 + av * add) * r ^ 2 * s1 ^ 2 else 0)
  else 0

private lemma pderiv_rwChr_eq (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (u v s c : Fin 4) :
    pderiv (rwChr k a u v s) c x = pchrRW k a u v s c x := by
  have hr : x 0 ≠ 0 := hch.1; have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1; have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
  have ha'1 : DifferentiableAt ℝ (deriv a) (x 3) := diffAt_deriv_of_contDiff2 ha2
  have hd_f : HasDerivAt (fun r : ℝ => 1 - k * r ^ 2) (-(2 * k * x 0)) (x 0) := by
    have h1 : HasDerivAt (fun r : ℝ => k * r ^ 2) (2 * k * x 0) (x 0) := by
      convert (hasDerivAt_pow 2 (x 0)).const_mul k using 1; ring
    convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h1 using 1; ring
  have hd_rf : HasDerivAt (fun r : ℝ => -(r * (1 - k * r ^ 2))) (-(1 - 3 * k * x 0 ^ 2)) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).mul hd_f).neg using 1; ring
  have hd_s2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  have hd_aad : HasDerivAt (fun t : ℝ => a t * deriv a t)
      (deriv a (x 3) ^ 2 + a (x 3) * deriv (deriv a) (x 3)) (x 3) := by
    convert ha1.hasDerivAt.mul ha'1.hasDerivAt using 1; ring
  have hd_invR : HasDerivAt (fun r : ℝ => r⁻¹) (-(x 0 ^ 2)⁻¹) (x 0) := by
    convert (hasDerivAt_id' (x 0)).inv hr using 1; ring
  have hd_H : HasDerivAt (fun t : ℝ => deriv a t / a t)
      ((deriv (deriv a) (x 3) * a (x 3) - deriv a (x 3) ^ 2) / a (x 3) ^ 2) (x 3) := by
    convert ha'1.hasDerivAt.div ha1.hasDerivAt ha using 1; ring
  have hd_cot : HasDerivAt (fun θ : ℝ => Real.cos θ / Real.sin θ) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs using 1
    field_simp [hs]; (try rw [Real.cos_sq']); ring
  have hd_000 : HasDerivAt (fun r : ℝ => k * r / (1 - k * r ^ 2))
      (k * (1 + k * x 0 ^ 2) / (1 - k * x 0 ^ 2) ^ 2) (x 0) := by
    have hnum : HasDerivAt (fun r : ℝ => k * r) k (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).const_mul k
    convert hnum.div hd_f hf using 1; field_simp [hf]; ring
  have hd_122 : HasDerivAt (fun θ : ℝ => -(Real.sin θ * Real.cos θ))
      (Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2) (x 1) := by
    convert ((Real.hasDerivAt_sin (x 1)).mul (Real.hasDerivAt_cos (x 1))).neg using 1; ring
  have hd_r2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 0) (x 0) := by
    convert hasDerivAt_pow 2 (x 0) using 1; ring
  have hd_finv : HasDerivAt (fun r : ℝ => (1 - k * r ^ 2)⁻¹)
      (2 * k * x 0 / (1 - k * x 0 ^ 2) ^ 2) (x 0) := by
    convert hd_f.inv hf using 1; ring
  induction s using fin4_cases <;> induction u using fin4_cases <;> induction v using fin4_cases
  all_goals
    change pderiv (fun z : Point 4 => rwChr k a _ _ _ z) c x = _
    simp only [rwChr, pchrRW, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false, pderiv_const]
  all_goals
    first
    | (refine (pderiv_coord4 (fun r : ℝ => k * r / (1 - k * r ^ 2)) 0 c x hd_000.differentiableAt).trans ?_
       rw [hd_000.deriv])
    | (refine (pderiv_coord4 (fun r : ℝ => -(r * (1 - k * r ^ 2))) 0 c x hd_rf.differentiableAt).trans ?_
       rw [hd_rf.deriv])
    | (have hfn : (fun z : Point 4 => -(z 0 * (1 - k * z 0 ^ 2) * Real.sin (z 1) ^ 2)) =
          fun z => (fun w : Point 4 => -(w 0 * (1 - k * w 0 ^ 2))) z * (fun w : Point 4 => Real.sin (w 1) ^ 2) z := by
        funext z; ring
       rw [hfn, pderiv_mul4 (diff_coord4 _ 0 x hd_rf.differentiableAt) (diff_coord4 _ 1 x hd_s2.differentiableAt),
         pderiv_coord4 _ 0 c x hd_rf.differentiableAt, pderiv_coord4 _ 1 c x hd_s2.differentiableAt,
         hd_rf.deriv, hd_s2.deriv]
       induction c using fin4_cases <;> (simp; try ring1))
    | (refine (pderiv_coord4 (fun t : ℝ => deriv a t / a t) 3 c x hd_H.differentiableAt).trans ?_
       rw [hd_H.deriv])
    | (refine (pderiv_coord4 (fun r : ℝ => r⁻¹) 0 c x hd_invR.differentiableAt).trans ?_
       rw [hd_invR.deriv])
    | (refine (pderiv_coord4 (fun θ : ℝ => -(Real.sin θ * Real.cos θ)) 1 c x hd_122.differentiableAt).trans ?_
       rw [hd_122.deriv])
    | (refine (pderiv_coord4 (fun θ : ℝ => Real.cos θ / Real.sin θ) 1 c x hd_cot.differentiableAt).trans ?_
       rw [hd_cot.deriv])
    | (have hfn : (fun z : Point 4 => a (z 3) * deriv a (z 3) / (1 - k * z 0 ^ 2)) =
          fun z => (fun w : Point 4 => a (w 3) * deriv a (w 3)) z * (fun w : Point 4 => (1 - k * w 0 ^ 2)⁻¹) z := by
        funext z; simp [div_eq_mul_inv]
       rw [hfn, pderiv_mul4 (diff_coord4 _ 3 x hd_aad.differentiableAt) (diff_coord4 _ 0 x hd_finv.differentiableAt),
         pderiv_coord4 _ 3 c x hd_aad.differentiableAt, pderiv_coord4 _ 0 c x hd_finv.differentiableAt,
         hd_aad.deriv, hd_finv.deriv]
       induction c using fin4_cases <;> (simp; try (field_simp [hf]; try ring1)))
    | (have hfn : (fun z : Point 4 => a (z 3) * deriv a (z 3) * z 0 ^ 2) =
          fun z => (fun w : Point 4 => a (w 3) * deriv a (w 3)) z * (fun w : Point 4 => w 0 ^ 2) z := rfl
       rw [hfn, pderiv_mul4 (diff_coord4 _ 3 x hd_aad.differentiableAt) (diff_coord4 _ 0 x hd_r2.differentiableAt),
         pderiv_coord4 _ 3 c x hd_aad.differentiableAt, pderiv_coord4 _ 0 c x hd_r2.differentiableAt,
         hd_aad.deriv, hd_r2.deriv]
       induction c using fin4_cases <;> (simp; try ring1))
    | (have hfn : (fun z : Point 4 => a (z 3) * deriv a (z 3) * z 0 ^ 2 * Real.sin (z 1) ^ 2) =
          fun z => (fun w : Point 4 => (fun u => a (u 3) * deriv a (u 3)) w * (fun u => u 0 ^ 2) w) z *
            (fun w : Point 4 => Real.sin (w 1) ^ 2) z := rfl
       have h31_diff : DifferentiableAt ℝ
           (fun w : Point 4 => (fun u : Point 4 => a (u 3) * deriv a (u 3)) w * (fun u : Point 4 => u 0 ^ 2) w) x :=
         (diff_coord4 _ 3 x hd_aad.differentiableAt).mul (diff_coord4 _ 0 x hd_r2.differentiableAt)
       have h31_pd : pderiv
           (fun w : Point 4 => (fun u : Point 4 => a (u 3) * deriv a (u 3)) w * (fun u : Point 4 => u 0 ^ 2) w) c x =
           if c = 0 then 2 * x 0 * a (x 3) * deriv a (x 3)
           else if c = 3 then (deriv a (x 3) ^ 2 + a (x 3) * deriv (deriv a) (x 3)) * x 0 ^ 2
           else 0 := by
         rw [pderiv_mul4 (diff_coord4 _ 3 x hd_aad.differentiableAt) (diff_coord4 _ 0 x hd_r2.differentiableAt),
           pderiv_coord4 _ 3 c x hd_aad.differentiableAt, pderiv_coord4 _ 0 c x hd_r2.differentiableAt,
           hd_aad.deriv, hd_r2.deriv]
         induction c using fin4_cases <;> (simp; try ring1)
       rw [hfn, pderiv_mul4 h31_diff (diff_coord4 _ 1 x hd_s2.differentiableAt),
         h31_pd, pderiv_coord4 _ 1 c x hd_s2.differentiableAt, hd_s2.deriv]
       induction c using fin4_cases <;> (simp; try ring1))
    | rfl

private noncomputable def rwRiem (k : ℝ) (a : ℝ → ℝ) (x : Point 4) (ρ σ μ ν : Fin 4) : ℝ :=
  let r := x 0; let f := 1 - k * r ^ 2; let s1 := Real.sin (x 1)
  let av := a (x 3); let ad := deriv a (x 3); let add := deriv (deriv a) (x 3)
  let Kp := ad ^ 2 + k
  if ρ = 0 ∧ σ = 1 ∧ μ = 0 ∧ ν = 1 then r ^ 2 * Kp
  else if ρ = 0 ∧ σ = 1 ∧ μ = 1 ∧ ν = 0 then -(r ^ 2 * Kp)
  else if ρ = 1 ∧ σ = 0 ∧ μ = 0 ∧ ν = 1 then -(Kp / f)
  else if ρ = 1 ∧ σ = 0 ∧ μ = 1 ∧ ν = 0 then Kp / f
  else if ρ = 0 ∧ σ = 2 ∧ μ = 0 ∧ ν = 2 then r ^ 2 * s1 ^ 2 * Kp
  else if ρ = 0 ∧ σ = 2 ∧ μ = 2 ∧ ν = 0 then -(r ^ 2 * s1 ^ 2 * Kp)
  else if ρ = 2 ∧ σ = 0 ∧ μ = 0 ∧ ν = 2 then -(Kp / f)
  else if ρ = 2 ∧ σ = 0 ∧ μ = 2 ∧ ν = 0 then Kp / f
  else if ρ = 1 ∧ σ = 2 ∧ μ = 1 ∧ ν = 2 then r ^ 2 * s1 ^ 2 * Kp
  else if ρ = 1 ∧ σ = 2 ∧ μ = 2 ∧ ν = 1 then -(r ^ 2 * s1 ^ 2 * Kp)
  else if ρ = 2 ∧ σ = 1 ∧ μ = 1 ∧ ν = 2 then -(r ^ 2 * Kp)
  else if ρ = 2 ∧ σ = 1 ∧ μ = 2 ∧ ν = 1 then r ^ 2 * Kp
  else if ρ = 0 ∧ σ = 3 ∧ μ = 0 ∧ ν = 3 then -(add / av)
  else if ρ = 0 ∧ σ = 3 ∧ μ = 3 ∧ ν = 0 then add / av
  else if ρ = 3 ∧ σ = 0 ∧ μ = 0 ∧ ν = 3 then -(av * add / f)
  else if ρ = 3 ∧ σ = 0 ∧ μ = 3 ∧ ν = 0 then av * add / f
  else if ρ = 1 ∧ σ = 3 ∧ μ = 1 ∧ ν = 3 then -(add / av)
  else if ρ = 1 ∧ σ = 3 ∧ μ = 3 ∧ ν = 1 then add / av
  else if ρ = 3 ∧ σ = 1 ∧ μ = 1 ∧ ν = 3 then -(av * add * r ^ 2)
  else if ρ = 3 ∧ σ = 1 ∧ μ = 3 ∧ ν = 1 then av * add * r ^ 2
  else if ρ = 2 ∧ σ = 3 ∧ μ = 2 ∧ ν = 3 then -(add / av)
  else if ρ = 2 ∧ σ = 3 ∧ μ = 3 ∧ ν = 2 then add / av
  else if ρ = 3 ∧ σ = 2 ∧ μ = 2 ∧ ν = 3 then -(av * add * r ^ 2 * s1 ^ 2)
  else if ρ = 3 ∧ σ = 2 ∧ μ = 3 ∧ ν = 2 then av * add * r ^ 2 * s1 ^ 2
  else 0

private lemma riemann_gRW_row (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (ρ σ μ ν : Fin 4) :
    riemann (gRW k a) x ρ σ μ ν =
      -pchrRW k a σ μ ρ ν x + pchrRW k a σ ν ρ μ x +
        (∑ α : Fin 4, rwChr k a σ ν α x * rwChr k a α μ ρ x) -
        (∑ α : Fin 4, rwChr k a σ μ α x * rwChr k a α ν ρ x) := by
  have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
  unfold riemann
  rw [pderiv_congr_nhds (christoffel2_gRW_eventuallyEq' k a x ha2 ha hch σ μ ρ),
      pderiv_congr_nhds (christoffel2_gRW_eventuallyEq' k a x ha2 ha hch σ ν ρ),
      pderiv_rwChr_eq k a x ha2 ha hch σ μ ρ ν,
      pderiv_rwChr_eq k a x ha2 ha hch σ ν ρ μ]
  simp only [christoffel2_gRW_eq' k a x ha1 ha hch]

private lemma riemann_gRW_0 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (σ μ ν : Fin 4) :
    riemann (gRW k a) x 0 σ μ ν = rwRiem k a x 0 σ μ ν := by
  have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
  have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
  rw [riemann_gRW_row k a x ha2 ha hch 0 σ μ ν]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    (simp only [Fin.sum_univ_four, rwChr, pchrRW, rwRiem, Fin.isValue, Fin.reduceEq,
       and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false,
       zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero];
     try (field_simp [ha, hr, hf, hf', hs]; (try rw [Real.cos_sq']); ring1))

private lemma riemann_gRW_1 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (σ μ ν : Fin 4) :
    riemann (gRW k a) x 1 σ μ ν = rwRiem k a x 1 σ μ ν := by
  have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
  have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
  rw [riemann_gRW_row k a x ha2 ha hch 1 σ μ ν]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    (simp only [Fin.sum_univ_four, rwChr, pchrRW, rwRiem, Fin.isValue, Fin.reduceEq,
       and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false,
       zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero];
     try (field_simp [ha, hr, hf, hf', hs]; (try rw [Real.cos_sq']); ring1))

private lemma riemann_gRW_2 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (σ μ ν : Fin 4) :
    riemann (gRW k a) x 2 σ μ ν = rwRiem k a x 2 σ μ ν := by
  have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
  have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
  rw [riemann_gRW_row k a x ha2 ha hch 2 σ μ ν]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    (simp only [Fin.sum_univ_four, rwChr, pchrRW, rwRiem, Fin.isValue, Fin.reduceEq,
       and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false,
       zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero];
     try (field_simp [ha, hr, hf, hf', hs]; (try rw [Real.cos_sq']); ring1))

private lemma riemann_gRW_3 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (σ μ ν : Fin 4) :
    riemann (gRW k a) x 3 σ μ ν = rwRiem k a x 3 σ μ ν := by
  have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
  have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
  rw [riemann_gRW_row k a x ha2 ha hch 3 σ μ ν]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    (simp only [Fin.sum_univ_four, rwChr, pchrRW, rwRiem, Fin.isValue, Fin.reduceEq,
       and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false,
       zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero];
     try (field_simp [ha, hr, hf, hf', hs]; (try rw [Real.cos_sq']); ring1))

private lemma riemann_gRW_eq (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (ρ σ μ ν : Fin 4) :
    riemann (gRW k a) x ρ σ μ ν = rwRiem k a x ρ σ μ ν := by
  induction ρ using fin4_cases
  · exact riemann_gRW_0 k a x ha2 ha hch σ μ ν
  · exact riemann_gRW_1 k a x ha2 ha hch σ μ ν
  · exact riemann_gRW_2 k a x ha2 ha hch σ μ ν
  · exact riemann_gRW_3 k a x ha2 ha hch σ μ ν

private lemma ricci_gRW_eq (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (σ μ : Fin 4) :
    ricci (gRW k a) x σ μ =
      if σ = 0 ∧ μ = 0 then
        -(a (x 3) * deriv (deriv a) (x 3) + 2 * (deriv a (x 3)) ^ 2 + 2 * k) / (1 - k * x 0 ^ 2)
      else if σ = 1 ∧ μ = 1 then
        -(x 0 ^ 2 * (a (x 3) * deriv (deriv a) (x 3) + 2 * (deriv a (x 3)) ^ 2 + 2 * k))
      else if σ = 2 ∧ μ = 2 then
        -(x 0 ^ 2 * Real.sin (x 1) ^ 2 *
          (a (x 3) * deriv (deriv a) (x 3) + 2 * (deriv a (x 3)) ^ 2 + 2 * k))
      else if σ = 3 ∧ μ = 3 then 3 * deriv (deriv a) (x 3) / a (x 3)
      else 0 := by
  have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
  have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
  unfold ricci
  simp_rw [riemann_gRW_eq k a x ha2 ha hch, Fin.sum_univ_four]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;>
    simp only [rwRiem, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add] <;>
    (try (field_simp [ha, hr, hf, hf', hs]; try ring1))

private lemma weylLow_gRW_row (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x)
    (ρ : Fin 4) (hzero : ∀ σ μ ν : Fin 4,
      gRW k a x ρ ρ * rwRiem k a x ρ σ μ ν +
        (1 / 2 : ℝ) * (gRW k a x ρ μ * ricci (gRW k a) x σ ν - gRW k a x ρ ν * ricci (gRW k a) x σ μ -
          gRW k a x σ μ * ricci (gRW k a) x ρ ν + gRW k a x σ ν * ricci (gRW k a) x ρ μ) -
        (ricciScalar (gRW k a) x / 6) * (gRW k a x ρ μ * gRW k a x σ ν - gRW k a x ρ ν * gRW k a x σ μ) = 0)
    (σ μ ν : Fin 4) :
    weylLow (gRW k a) x ρ σ μ ν = 0 := by
  unfold weylLow riemannLow
  rw [Finset.sum_eq_single ρ
    (fun lam _ hne => by simp [gRW, Matrix.diagonal_apply_ne _ hne.symm]) (by simp)]
  rw [riemann_gRW_eq k a x ha2 ha hch ρ σ μ ν]
  exact hzero σ μ ν

/-! ### Helper for Schwarzschild `riemann (gSchw α) x 0 3 0 3` -/

private noncomputable def schwChr03 (α : ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  if μ = 0 ∧ ν = 0 ∧ σ = 0 then -α / (2 * x 0 * (x 0 - α))
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 then -(x 0 - α)
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 then -(x 0 - α) * Real.sin (x 1) ^ 2
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 then α * (x 0 - α) / (2 * x 0 ^ 3)
  else if (μ = 0 ∧ ν = 1 ∧ σ = 1) ∨ (μ = 1 ∧ ν = 0 ∧ σ = 1) then 1 / x 0
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 then -Real.sin (x 1) * Real.cos (x 1)
  else if (μ = 0 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 0 ∧ σ = 2) then 1 / x 0
  else if (μ = 1 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 1 ∧ σ = 2) then Real.cos (x 1) / Real.sin (x 1)
  else if (μ = 0 ∧ ν = 3 ∧ σ = 3) ∨ (μ = 3 ∧ ν = 0 ∧ σ = 3) then α / (2 * x 0 * (x 0 - α))
  else 0

private lemma riemann_gSchw_0303 (α : ℝ) (x : Point 4) (hch : schwChart α x) :
    riemann (gSchw α) x 0 3 0 3 = -(α * (x 0 - α) / x 0 ^ 4) := by
  have hr := hch.1; have hra := hch.2.1; have hs := hch.2.2
  have hsub : x 0 - α ≠ 0 := sub_ne_zero.mpr hra
  have hchr_eq : ∀ z : Point 4, schwChart α z → ∀ μ ν σ : Fin 4,
      christoffel2 (gSchw α) μ ν σ z = schwChr03 α μ ν σ z := by
    intro z hcz μ ν σ
    have hzr := hcz.1; have hza := hcz.2.1; have hzs := hcz.2.2
    have hzsub : z 0 - α ≠ 0 := sub_ne_zero.mpr hza
    have hinvz : invMetric (gSchw α) z = gSchwInv α z := ((eqSchwarzschildMetric α z).2.2 hcz).2
    have hfz : 1 - α / z 0 ≠ 0 := by
      intro h; apply hzsub; have : α / z 0 = 1 := by linarith
      have : α = z 0 := (div_eq_iff hzr).mp this |>.trans (one_mul _); linarith
    have hp00 : ∀ c : Fin 4, pderiv (fun w => gSchw α w 0 0) c z =
        if c = 0 then α / (z 0 - α) ^ 2 else 0 := by
      intro c
      have hfn : (fun w => gSchw α w 0 0) = fun w => (fun r : ℝ => -((1 - α / r)⁻¹)) (w 0) := by
        funext w; simp [gSchw]
      have hd1 : HasDerivAt (fun r : ℝ => 1 - α / r) (α / z 0 ^ 2) (z 0) := by
        convert (hasDerivAt_const (z 0) (1 : ℝ)).sub
          (by convert (hasDerivAt_const (z 0) α).div (hasDerivAt_id' (z 0)) hzr using 1; try ring1) using 1
        ring
      have hd : HasDerivAt (fun r : ℝ => -((1 - α / r)⁻¹)) (α / (z 0 - α) ^ 2) (z 0) := by
        convert (hd1.inv hfz).neg using 1; field_simp [hzr, hzsub, hfz]
      rw [hfn, pderiv_coord4 _ 0 c z hd.differentiableAt, hd.deriv]
    have hp11 : ∀ c : Fin 4, pderiv (fun w => gSchw α w 1 1) c z =
        if c = 0 then -(2 * z 0) else 0 := by
      intro c
      have hfn : (fun w => gSchw α w 1 1) = fun w => (fun r : ℝ => -(r ^ 2)) (w 0) := by
        funext w; simp [gSchw]
      have hd : HasDerivAt (fun r : ℝ => -(r ^ 2)) (-(2 * z 0)) (z 0) := by
        convert (hasDerivAt_pow 2 (z 0)).neg using 1; ring
      rw [hfn, pderiv_coord4 _ 0 c z hd.differentiableAt, hd.deriv]
    have hp22 : ∀ c : Fin 4, pderiv (fun w => gSchw α w 2 2) c z =
        if c = 0 then -(2 * z 0 * Real.sin (z 1) ^ 2)
        else if c = 1 then -(2 * z 0 ^ 2 * Real.sin (z 1) * Real.cos (z 1))
        else 0 := by
      intro c
      have hfn : (fun w => gSchw α w 2 2) =
          fun w => (fun u => -(u 0 ^ 2)) w * (fun u => Real.sin (u 1) ^ 2) w := by
        funext w; simp [gSchw]
      have hd0 : HasDerivAt (fun r : ℝ => -(r ^ 2)) (-(2 * z 0)) (z 0) := by
        convert (hasDerivAt_pow 2 (z 0)).neg using 1; ring
      have hd1 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (z 1) * Real.cos (z 1)) (z 1) := by
        convert (Real.hasDerivAt_sin (z 1)).pow 2 using 1; ring
      rw [hfn, pderiv_mul4 (diff_coord4 _ 0 z hd0.differentiableAt) (diff_coord4 _ 1 z hd1.differentiableAt),
        pderiv_coord4 _ 0 c z hd0.differentiableAt, pderiv_coord4 _ 1 c z hd1.differentiableAt,
        hd0.deriv, hd1.deriv]
      induction c using fin4_cases <;> simp <;> ring
    have hp33 : ∀ c : Fin 4, pderiv (fun w => gSchw α w 3 3) c z =
        if c = 0 then α / z 0 ^ 2 else 0 := by
      intro c
      have hfn : (fun w => gSchw α w 3 3) = fun w => (fun r : ℝ => 1 - α / r) (w 0) := by
        funext w; simp [gSchw]
      have hd : HasDerivAt (fun r : ℝ => 1 - α / r) (α / z 0 ^ 2) (z 0) := by
        convert (hasDerivAt_const (z 0) (1 : ℝ)).sub
          (by convert (hasDerivAt_const (z 0) α).div (hasDerivAt_id' (z 0)) hzr using 1; try ring1) using 1
        ring
      rw [hfn, pderiv_coord4 _ 0 c z hd.differentiableAt, hd.deriv]
    have hpoff : ∀ {a b : Fin 4}, a ≠ b → ∀ c : Fin 4, pderiv (fun w => gSchw α w a b) c z = 0 := by
      intro a b hab c
      have hfn : (fun w => gSchw α w a b) = fun _ => (0 : ℝ) := by
        funext w; simp [gSchw, Matrix.diagonal_apply_ne _ hab]
      rw [hfn, pderiv_const]
    unfold christoffel2 christoffel1
    rw [hinvz, Fin.sum_univ_four]
    induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
      (simp only [gSchwInv, schwChr03, Matrix.diagonal_apply,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
         Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ne_eq, not_false_eq_true, reduceCtorEq,
         and_self, and_false, false_and, and_true, true_and, or_self, or_false, false_or, true_or, or_true,
         ite_true, ite_false,
         zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
         hp00 _, hp11 _, hp22 _, hp33 _,
         hpoff (by decide : (0 : Fin 4) ≠ 1) _, hpoff (by decide : (0 : Fin 4) ≠ 2) _,
         hpoff (by decide : (0 : Fin 4) ≠ 3) _, hpoff (by decide : (1 : Fin 4) ≠ 0) _,
         hpoff (by decide : (1 : Fin 4) ≠ 2) _, hpoff (by decide : (1 : Fin 4) ≠ 3) _,
         hpoff (by decide : (2 : Fin 4) ≠ 0) _, hpoff (by decide : (2 : Fin 4) ≠ 1) _,
         hpoff (by decide : (2 : Fin 4) ≠ 3) _, hpoff (by decide : (3 : Fin 4) ≠ 0) _,
         hpoff (by decide : (3 : Fin 4) ≠ 1) _, hpoff (by decide : (3 : Fin 4) ≠ 2) _];
       try (field_simp [hzr, hzsub, hzs]; try ring1))
  have hopen : IsOpen {z : Point 4 | schwChart α z} :=
    (isOpen_ne.preimage (continuous_apply 0)).inter
      ((isOpen_ne.preimage (continuous_apply 0)).inter (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 1))))
  have hev : ∀ μ ν σ : Fin 4, christoffel2 (gSchw α) μ ν σ =ᶠ[𝓝 x] schwChr03 α μ ν σ := by
    intro μ ν σ
    filter_upwards [hopen.mem_nhds hch] with z hz
    exact hchr_eq z hz μ ν σ
  have hp300 : pderiv (christoffel2 (gSchw α) 3 0 0) 3 x = 0 := by
    rw [pderiv_congr_nhds (hev 3 0 0)]
    have hfn : schwChr03 α 3 0 0 = fun _ => (0 : ℝ) := by
      funext z; simp [schwChr03]
    rw [hfn, pderiv_const]
  have hp330 : pderiv (christoffel2 (gSchw α) 3 3 0) 0 x = α * (3 * α - 2 * x 0) / (2 * x 0 ^ 4) := by
    rw [pderiv_congr_nhds (hev 3 3 0)]
    have hfn : schwChr03 α 3 3 0 = fun z => (fun r : ℝ => α * (r - α) / (2 * r ^ 3)) (z 0) := by
      funext z; simp [schwChr03]
    have hd : HasDerivAt (fun r : ℝ => α * (r - α) / (2 * r ^ 3))
        (α * (3 * α - 2 * x 0) / (2 * x 0 ^ 4)) (x 0) := by
      have hnum : HasDerivAt (fun r : ℝ => α * (r - α)) α (x 0) := by
        simpa using ((hasDerivAt_id' (x 0)).sub_const α).const_mul α
      have hden : HasDerivAt (fun r : ℝ => 2 * r ^ 3) (6 * x 0 ^ 2) (x 0) := by
        convert (hasDerivAt_pow 3 (x 0)).const_mul 2 using 1; ring
      convert hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr)) using 1
      field_simp [hr]; ring
    rw [hfn, pderiv_coord4 _ 0 0 x hd.differentiableAt, hd.deriv]; simp
  unfold riemann
  rw [hp300, hp330, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [hchr_eq x hch, schwChr03, Fin.isValue, Fin.reduceEq,
    and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
  field_simp [hr, hsub]; try ring1

theorem eqWeylFLRWFlatAndSchwarzschildTidal : EqWeylFLRWFlatAndSchwarzschildTidal := by
  refine ⟨?_, ?_⟩
  · intro k a x ha2 ha hch
    have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
    have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
    have hscal : ricciScalar (gRW k a) x =
        6 * (deriv (deriv a) (x 3) / a (x 3) + ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2) :=
      (eqRWEinsteinEquations.1 k 0 0 a (fun _ => 0) (fun _ => 0) x ha2 ha hch).2.1
    have hric_rw := ricci_gRW_eq k a x ha2 ha hch
    have hweyl_zero : ∀ ρ σ μ ν : Fin 4, weylLow (gRW k a) x ρ σ μ ν = 0 := by
      intro ρ
      induction ρ using fin4_cases <;>
        (refine weylLow_gRW_row k a x ha2 ha hch _ (fun σ μ ν => ?_);
         induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
           simp only [gRW, gFLRW, rwRiem, hric_rw, hscal, Matrix.diagonal_apply,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
             Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq,
             and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true,
             ite_true, ite_false,
             zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;>
           (try (field_simp [ha, hr, hf, hf', hs]; try ring1)))
    have hsq_zero : weylSq (gRW k a) x = 0 := by
      unfold weylSq
      simp only [hweyl_zero, mul_zero, Finset.sum_const_zero]
    exact ⟨hweyl_zero, hsq_zero⟩
  · intro α x hch
    have hr := hch.1; have hra := hch.2.1; have _hs := hch.2.2
    have hsub : x 0 - α ≠ 0 := sub_ne_zero.mpr hra
    have hvac := eqSchwarzschildVacuum α x hch
    have hric : ∀ μ ν : Fin 4, ricci (gSchw α) x μ ν = 0 := hvac.1
    have hscal : ricciScalar (gSchw α) x = 0 := hvac.2.1
    have hgsym : (gSchw α x)ᵀ = gSchw α x := by
      ext i j; induction i using fin4_cases <;> induction j using fin4_cases <;> simp [gSchw]
    have hdet : IsUnit (gSchw α x).det := ((eqSchwarzschildMetric α x).2.2 hch).1.isUnit
    have hweyl_sq : weylSq (gSchw α) x = 12 * α ^ 2 / x 0 ^ 6 := by
      rw [(eqWeylTensorSymmetriesAndTraceFree.2.2 (gSchw α) x hric).2 hgsym hdet,
        eqSchwarzschildKretschmann α x hch]
    have hweyl_0303 : weylLow (gSchw α) x 0 3 0 3 = α / x 0 ^ 3 := by
      unfold weylLow riemannLow
      simp only [hric, hscal, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single 0
        (fun lam _ hne => by simp [gSchw, Matrix.diagonal_apply_ne _ hne.symm]) (by simp)]
      rw [riemann_gSchw_0303 α x hch]
      simp [gSchw]
      field_simp [hr, hsub]; try ring1
    exact ⟨hweyl_0303, hweyl_sq, fun hα0 => by
      rw [hweyl_sq]
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα0)) (pow_ne_zero 6 hr)⟩

/-! ## 4. Penrose (1963/1965) conformal pullback of Minkowski space on the open diamond in Einstein's cylinder -/

private lemma penroseOmega_eq (T χ : ℝ) : penroseOmega T χ = Real.cos T + Real.cos χ := by
  unfold penroseOmega
  rw [Real.two_mul_cos_mul_cos, show (T + χ) / 2 - (T - χ) / 2 = χ by ring,
    show (T + χ) / 2 + (T - χ) / 2 = T by ring, add_comm]

theorem eqPenroseConformalCompactification : EqPenroseConformalCompactification := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact penroseOmega_eq
  · intro y hdiam
    rcases hdiam with ⟨hχ_pos, hsum_lt⟩
    have hOm_eq : penroseOmega (y 3) (y 0) = Real.cos (y 3) + Real.cos (y 0) := penroseOmega_eq _ _
    have hpi_half : (-(Real.pi / 2) < (y 3 + y 0) / 2 ∧ (y 3 + y 0) / 2 < Real.pi / 2) ∧
        (-(Real.pi / 2) < (y 3 - y 0) / 2 ∧ (y 3 - y 0) / 2 < Real.pi / 2) := by
      have hab : |y 3| < Real.pi - y 0 := by linarith
      obtain ⟨hT1, hT2⟩ := abs_lt.mp hab
      constructor <;> constructor <;> linarith
    have hcPlus : 0 < Real.cos ((y 3 + y 0) / 2) := Real.cos_pos_of_mem_Ioo hpi_half.1
    have hcMinus : 0 < Real.cos ((y 3 - y 0) / 2) := Real.cos_pos_of_mem_Ioo hpi_half.2
    have hcPlus_ne : Real.cos ((y 3 + y 0) / 2) ≠ 0 := hcPlus.ne'
    have hcMinus_ne : Real.cos ((y 3 - y 0) / 2) ≠ 0 := hcMinus.ne'
    have hOm_pos : 0 < penroseOmega (y 3) (y 0) := by unfold penroseOmega; positivity
    have hχ_lt_pi : y 0 < Real.pi := by have : 0 ≤ |y 3| := abs_nonneg (y 3); linarith
    have hsχ_pos : 0 < Real.sin (y 0) := Real.sin_pos_of_pos_of_lt_pi hχ_pos hχ_lt_pi
    have hr_id : (Real.tan ((y 3 + y 0) / 2) - Real.tan ((y 3 - y 0) / 2)) / 2 =
        Real.sin (y 0) / penroseOmega (y 3) (y 0) := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      unfold penroseOmega
      have hsin_sub :
          Real.sin ((y 3 + y 0) / 2) * Real.cos ((y 3 - y 0) / 2) -
          Real.sin ((y 3 - y 0) / 2) * Real.cos ((y 3 + y 0) / 2) = Real.sin (y 0) := by
        have hs := Real.sin_sub ((y 3 + y 0) / 2) ((y 3 - y 0) / 2)
        have harg : (y 3 + y 0) / 2 - (y 3 - y 0) / 2 = y 0 := by ring
        rw [harg] at hs; linarith
      field_simp [hcPlus_ne, hcMinus_ne]; linarith
    have hr_pos : 0 < penroseToMink y 0 := by
      dsimp [penroseToMink]; rw [hr_id]; exact div_pos hsχ_pos hOm_pos
    have hpd : ∀ a μ : Fin 4, pderiv (fun z => penroseToMink z a) μ y = penroseJac y a μ := by
      let pr0 : Point 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      let pr3 : Point 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 3
      let sPlus := (Real.cos ((y 3 + y 0) / 2) ^ 2)⁻¹
      let sMinus := (Real.cos ((y 3 - y 0) / 2) ^ 2)⁻¹
      have huP : HasFDerivAt (fun z : Point 4 => (z 3 + z 0) / 2) ((1 / 2 : ℝ) • (pr3 + pr0)) y := by
        have hfn : (fun z : Point 4 => (z 3 + z 0) / 2) = fun z => (1 / 2 : ℝ) • (pr3 z + pr0 z) := by
          funext z; simp [pr0, pr3]; ring
        rw [hfn]
        exact (pr3.hasFDerivAt.add pr0.hasFDerivAt).const_smul (1 / 2 : ℝ)
      have huM : HasFDerivAt (fun z : Point 4 => (z 3 - z 0) / 2) ((1 / 2 : ℝ) • (pr3 - pr0)) y := by
        have hfn : (fun z : Point 4 => (z 3 - z 0) / 2) = fun z => (1 / 2 : ℝ) • (pr3 z - pr0 z) := by
          funext z; simp [pr0, pr3]; ring
        rw [hfn]
        exact (pr3.hasFDerivAt.sub pr0.hasFDerivAt).const_smul (1 / 2 : ℝ)
      have htanP : HasFDerivAt (fun z : Point 4 => Real.tan ((z 3 + z 0) / 2))
          ((sPlus / 2) • (pr3 + pr0)) y := by
        refine ((Real.hasDerivAt_tan hcPlus_ne).comp_hasFDerivAt y huP).congr_fderiv ?_
        ext v; simp [sPlus, pr0, pr3]; ring
      have htanM : HasFDerivAt (fun z : Point 4 => Real.tan ((z 3 - z 0) / 2))
          ((sMinus / 2) • (pr3 - pr0)) y := by
        refine ((Real.hasDerivAt_tan hcMinus_ne).comp_hasFDerivAt y huM).congr_fderiv ?_
        ext v; simp [sMinus, pr0, pr3]; ring
      intro a μ
      induction a using fin4_cases
      · have hder : HasFDerivAt (fun z : Point 4 => penroseToMink z 0)
            ((1 / 2 : ℝ) • ((sPlus / 2) • (pr3 + pr0) - (sMinus / 2) • (pr3 - pr0))) y :=
          ((htanP.sub htanM).const_smul (c := (1 / 2 : ℝ))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => by simp [penroseToMink]; ring)
        rw [pderiv, hder.fderiv]
        induction μ using fin4_cases <;>
          simp [penroseJac, Matrix.of_apply, sPlus, sMinus, pr0, pr3, Pi.single_apply] <;> ring
      · have hfn : (fun z => penroseToMink z 1) = fun z => (fun t : ℝ => t) (z 1) := rfl
        rw [hfn, pderiv_coord4 (fun t : ℝ => t) 1 μ y differentiableAt_id, deriv_id'']
        induction μ using fin4_cases <;> simp [penroseJac, Matrix.of_apply]
      · have hfn : (fun z => penroseToMink z 2) = fun z => (fun t : ℝ => t) (z 2) := rfl
        rw [hfn, pderiv_coord4 (fun t : ℝ => t) 2 μ y differentiableAt_id, deriv_id'']
        induction μ using fin4_cases <;> simp [penroseJac, Matrix.of_apply]
      · have hder : HasFDerivAt (fun z : Point 4 => penroseToMink z 3)
            ((1 / 2 : ℝ) • ((sPlus / 2) • (pr3 + pr0) + (sMinus / 2) • (pr3 - pr0))) y :=
          ((htanP.add htanM).const_smul (c := (1 / 2 : ℝ))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => by simp [penroseToMink]; ring)
        rw [pderiv, hder.fderiv]
        induction μ using fin4_cases <;>
          simp [penroseJac, Matrix.of_apply, sPlus, sMinus, pr0, pr3, Pi.single_apply] <;> ring
    refine ⟨hOm_pos, hr_pos, hpd, ?_⟩
    have hOm_ne : penroseOmega (y 3) (y 0) ≠ 0 := hOm_pos.ne'
    have hOm_sq_inv : (penroseOmega (y 3) (y 0) ^ 2)⁻¹ =
        ((Real.cos ((y 3 + y 0) / 2) ^ 2)⁻¹ * (Real.cos ((y 3 - y 0) / 2) ^ 2)⁻¹) / 4 := by
      unfold penroseOmega
      field_simp [hcPlus_ne, hcMinus_ne]; ring
    ext i j
    induction i using fin4_cases <;> induction j using fin4_cases <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_four,
        penroseJac, Matrix.of_apply, gMinkSpherical, gEinsteinCylinder, gRW, gFLRW, penroseToMink,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add] <;>
      (try rw [hr_id, hOm_sq_inv]) <;>
      (try unfold penroseOmega at *; field_simp [hcPlus_ne, hcMinus_ne, hOm_ne]; ring)
  · intro χ θ φ hχ0 hχpi
    have hOm_eq : ∀ T : ℝ, penroseOmega T χ = Real.cos T + Real.cos χ := fun T => penroseOmega_eq T χ
    have hzero : penroseOmega (Real.pi - χ) χ = 0 := by
      rw [hOm_eq, Real.cos_pi_sub]; ring
    have hfn : (fun s : ℝ => penroseOmega s χ) = fun s => Real.cos s + Real.cos χ := funext hOm_eq
    have hd : HasDerivAt (fun s : ℝ => Real.cos s + Real.cos χ) (-(Real.sin (Real.pi - χ))) (Real.pi - χ) := by
      simpa using (Real.hasDerivAt_cos (Real.pi - χ)).add_const (Real.cos χ)
    have hder : deriv (fun s : ℝ => penroseOmega s χ) (Real.pi - χ) = -(Real.sin χ) := by
      rw [hfn, hd.deriv, Real.sin_pi_sub]
    have hne : -(Real.sin χ) ≠ 0 := neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hχ0 hχpi).ne'
    have hdet : (gEinsteinCylinder ![χ, θ, φ, Real.pi - χ]).det = -(Real.sin χ ^ 4 * Real.sin θ ^ 2) := by
      simp [gEinsteinCylinder, gFLRW, Matrix.det_diagonal, Fin.prod_univ_four]; ring
    exact ⟨hzero, hder, hne, hdet⟩
  · intro u
    have ht1 : Tendsto (fun r : ℝ => u + 2 * r) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨(b - u) / 2, fun r hr => by linarith⟩
    have hlim_plus : Tendsto (fun r : ℝ => Real.arctan ((u + r) + r)) atTop (𝓝 (Real.pi / 2)) := by
      simp_rw [show ∀ r : ℝ, (u + r) + r = u + 2 * r from fun r => by ring]
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht1
    have hlim_minus : Tendsto (fun r : ℝ => Real.arctan ((u + r) - r)) atTop (𝓝 (Real.arctan u)) := by
      simp_rw [show ∀ r : ℝ, (u + r) - r = u from fun r => by ring]
      exact tendsto_const_nhds
    exact ⟨hlim_plus.add hlim_minus, hlim_plus.sub hlim_minus⟩

end Einstein1963.WeylPenrose
