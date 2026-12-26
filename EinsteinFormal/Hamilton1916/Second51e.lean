import EinsteinFormal.Hamilton1916.Defs51e
import EinsteinFormal.Hamilton1916.Proofs51

/-!
# The partial integration (2) at a point, for fields and coefficients given on open sets (1916 *Hamilton*), leg 51e

`eq2_at`: the identity of `Eq2` (A) at a point where `a` is C¹ at the value of the field and the field is C²; `Wdiv_contDiffAt`;
`Hstar_contDiffOn`: `ℌ* = h1st a + R` is C² where `a` is C³ and `R` C².
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd pd2 pd_mul pd_eq_of_eventuallyEq differentiableAt_pd pd_sum pd2_comm)

variable {a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}

lemma coeff_at {n : WithTop ℕ∞} {G : Fin 4 → Fin 4 → ℝ} (ha : ContDiffAt ℝ n a G) (σ τ μ ν : Fin 4) :
    ContDiffAt ℝ n (fun G => a G σ τ μ ν) G :=
  contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp ha σ) τ) μ) ν

lemma entry_at {n : WithTop ℕ∞} {Gu : Pt → Fin 4 → Fin 4 → ℝ} {x : Pt} (h : ContDiffAt ℝ n Gu x) (μ ν : Fin 4) :
    ContDiffAt ℝ n (fun z => Gu z μ ν) x :=
  contDiffAt_pi.mp (contDiffAt_pi.mp h μ) ν

lemma pd_at {f : Pt → ℝ} {x : Pt} (hf : ContDiffAt ℝ 2 f x) (c : Fin 4) : ContDiffAt ℝ 1 (pd f c) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

lemma Wdiv_contDiffAt {Gu : Pt → Fin 4 → Fin 4 → ℝ} {x : Pt} (ha : ContDiffAt ℝ 1 a (Gu x)) (hG : ContDiffAt ℝ 2 Gu x)
    (σ : Fin 4) : ContDiffAt ℝ 1 (Wdiv a Gu σ) x := by
  unfold Wdiv
  exact ContDiffAt.sum fun τ _ => ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ =>
    ((coeff_at ha σ τ μ ν).comp x (hG.of_le (by norm_num))).mul (pd_at (entry_at hG μ ν) τ)

lemma fderiv_jet1 {Gu : Pt → Fin 4 → Fin 4 → ℝ} {x : Pt} (hd : DifferentiableAt ℝ Gu x) (c : Fin 4) :
    fderiv ℝ Gu x (Pi.single c 1) = jet1 Gu x c := by
  funext μ ν
  change _ = fderiv ℝ (fun z => Gu z μ ν) x (Pi.single c 1)
  rw [fderiv_apply (differentiableAt_pi.mp hd μ) ν, fderiv_apply hd μ]
  rfl

/-- (2) at a point. -/
lemma eq2_at {Gu : Pt → Fin 4 → Fin 4 → ℝ} {x : Pt} (ha : ContDiffAt ℝ 1 a (Gu x)) (hG : ContDiffAt ℝ 2 Gu x) :
    h2nd a Gu x = h1st a (Gu x) (jet1 Gu x) + ∑ σ, pd (Wdiv a Gu σ) σ x := by
  have hGd := hG.differentiableAt (by norm_num)
  have hA : ∀ σ τ μ ν, DifferentiableAt ℝ (fun z => a (Gu z) σ τ μ ν) x := fun σ τ μ ν =>
    ((coeff_at ha σ τ μ ν).differentiableAt one_ne_zero).comp x hGd
  have hP : ∀ τ μ ν, DifferentiableAt ℝ (pd (fun z => Gu z μ ν) τ) x := fun τ μ ν => differentiableAt_pd (entry_at hG μ ν) τ
  have hW : ∀ σ, pd (Wdiv a Gu σ) σ x = ∑ τ, ∑ μ, ∑ ν,
      (a (Gu x) σ τ μ ν * pd2 (fun z => Gu z μ ν) σ τ x
        + fderiv ℝ (fun G => a G σ τ μ ν) (Gu x) (jet1 Gu x σ) * jet1 Gu x τ μ ν) := by
    intro σ
    have ht : ∀ τ μ ν, DifferentiableAt ℝ (fun z => a (Gu z) σ τ μ ν * pd (fun y => Gu y μ ν) τ z) x :=
      fun τ μ ν => (hA σ τ μ ν).mul (hP τ μ ν)
    unfold Wdiv
    rw [pd_sum (fun τ => DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ => ht τ μ ν)]
    refine sum_congr rfl fun τ _ => ?_
    rw [pd_sum (fun μ => DifferentiableAt.fun_sum fun ν _ => ht τ μ ν)]
    refine sum_congr rfl fun μ _ => ?_
    rw [pd_sum (ht τ μ)]
    refine sum_congr rfl fun ν _ => ?_
    have hchain : pd (fun z => a (Gu z) σ τ μ ν) σ x =
        fderiv ℝ (fun G => a G σ τ μ ν) (Gu x) (jet1 Gu x σ) := by
      unfold pd
      rw [fderiv_fun_comp x ((coeff_at ha σ τ μ ν).differentiableAt one_ne_zero) hGd, ContinuousLinearMap.comp_apply,
        fderiv_jet1 hGd]
    rw [pd_mul (hA σ τ μ ν) (hP τ μ ν), hchain, pd2_comm (entry_at hG μ ν) σ τ]
    change a (Gu x) σ τ μ ν * pd2 (fun z => Gu z μ ν) τ σ x + jet1 Gu x τ μ ν * _ = _
    ring
  simp only [hW, h2nd, h1st, sum_add_distrib]
  ring

lemma Hstar_contDiffOn {m : ℕ}
    {R : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ}
    {A : Set (Fin 4 → Fin 4 → ℝ)} {O : Set (JetH m)} (hA : IsOpen A) (ha : ContDiffOn ℝ 3 a A)
    (hR : ContDiffOn ℝ 2 (ofJetH R) O) :
    ContDiffOn ℝ 2 (ofJetH (Hstar a R)) ({p : JetH m | p.1 ∈ A} ∩ O) := by
  refine ContDiffOn.add (f := fun p : JetH m => h1st a p.1 p.2.1) (fun p hp => ?_) (hR.mono fun p hp => hp.2)
  have hap : ContDiffAt ℝ 3 a p.1 := (ha p.1 hp.1).contDiffAt (hA.mem_nhds hp.1)
  refine ContDiffAt.contDiffWithinAt ?_
  unfold h1st
  refine (ContDiffAt.sum fun σ _ => ContDiffAt.sum fun τ _ => ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ => ?_).neg
  have h1 : ContDiffAt ℝ 2 (fun p : JetH m => fderiv ℝ (fun G' => a G' σ τ μ ν) p.1) p :=
    ContDiffAt.comp (f := fun p : JetH m => p.1) p ((coeff_at hap σ τ μ ν).fderiv_right (m := 2) (by norm_num)) contDiffAt_fst
  exact (h1.clm_apply (by fun_prop)).mul (by fun_prop)

end Einstein1916.Hamilton
