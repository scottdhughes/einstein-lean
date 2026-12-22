import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.DeSitter1918.Proofs56

/-!
# Corollaries: *Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen* (1918), leg 56

Two gaps in what `Statements56.lean` states:
* `eqScheinbar` and `eqEcht` carry a chart's field back to (2) but do not say that the substitution is a change of
  coordinates: `jac_PhiHem_det_ne_zero` and `jac_PhiHyp_det_ne_zero` give an invertible Jacobian wherever (2) is regular
  (g ≠ 0), the second where also cos ψ ≠ 0, so by the inverse function theorem (not invoked here) the substitution is a
  local diffeomorphism there;
* `eqEcht` leaves out the points of the surface r = πR/2 with ψ = π/2: `eqEcht_surface` covers every point of the
  surface, with Klein's (2) (CPAE 8 Doc. 566) solved for ξ (`PhiHyp`), for η (`PhiHypEta`) or for ζ (`PhiHypZeta`),
  the field `gHyp` the same in the three charts.
`pull_PhiHypEta` and `pull_PhiHypZeta` do not assume 0 < c.
-/

namespace Einstein1918.DeSitter

open Matrix Finset Filter Topology
open Einstein1915.Nov4 (Pt pd pd2 br)
open Einstein1916.Grundlage (sqrtg gup chr23 R44 S44 jac)
open Einstein1917.Kosmologie (G13 Field13a Alg13a rhsM lowM scalM hE)

/-- The carried-back field is Jᵀ G(Φ(x)) J with J = `jac Φ x`. -/
theorem pullG_eq_mul (G : Pt → Matrix (Fin 4) (Fin 4) ℝ) (Φ : Pt → Pt) (x : Pt) :
    pullG G Φ x = (jac Φ x)ᵀ * G (Φ x) * jac Φ x := by
  ext μ ν
  simp only [pullG, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Where (2) is regular (g ≠ 0), the hemisphere substitution has an invertible Jacobian. -/
theorem jac_PhiHem_det_ne_zero {R c : ℝ} (hR : 0 < R) (hc : 0 < c) {x : Pt} (hx : (gDS R c x).det ≠ 0) :
    (jac (PhiHem R) x).det ≠ 0 := by
  have hcos : Real.cos (x 0 / R) ≠ 0 := by
    intro hz
    apply hx
    simp [gDS, Matrix.det_diagonal, Fin.prod_univ_four, hz]
  have hp := ((eqScheinbar R c hR hc).2 x hcos).2
  intro hj
  apply hx
  rw [← hp, pullG_eq_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hj]
  ring

/-- Where (2) is regular (g ≠ 0) and cos ψ ≠ 0, Klein's substitution has an invertible Jacobian. -/
theorem jac_PhiHyp_det_ne_zero {R c : ℝ} (hR : 0 < R) (hc : 0 < c) {x : Pt} (hx : (gDS R c x).det ≠ 0)
    (hψ : Real.cos (x 1) ≠ 0) : (jac (PhiHyp R c) x).det ≠ 0 := by
  have hsin : Real.sin (x 0 / R) ≠ 0 := by
    intro hz
    apply hx
    simp [gDS, Matrix.det_diagonal, Fin.prod_univ_four, hz]
  have hp := ((eqEcht R c hR hc).2.1 x (mul_ne_zero hsin hψ)).2
  intro hj
  apply hx
  rw [← hp, pullG_eq_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hj]
  ring

/-- Klein's (2) with the quasi-sphere solved for η: the chart's coordinates are (ξ, ζ, v, ω),
y = (R sin(r/R) cos ψ, R sin(r/R) sin ψ sin θ, R cos(r/R) Cosh(ct/R), R cos(r/R) Sinh(ct/R)). -/
noncomputable def PhiHypEta (R c : ℝ) (x : Pt) : Pt :=
  ![R * Real.sin (x 0 / R) * Real.cos (x 1), R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2),
    R * Real.cos (x 0 / R) * Real.cosh (c * x 3 / R), R * Real.cos (x 0 / R) * Real.sinh (c * x 3 / R)]

/-- Klein's (2) with the quasi-sphere solved for ζ: the chart's coordinates are (ξ, η, v, ω),
y = (R sin(r/R) cos ψ, R sin(r/R) sin ψ cos θ, R cos(r/R) Cosh(ct/R), R cos(r/R) Sinh(ct/R)). -/
noncomputable def PhiHypZeta (R c : ℝ) (x : Pt) : Pt :=
  ![R * Real.sin (x 0 / R) * Real.cos (x 1), R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2),
    R * Real.cos (x 0 / R) * Real.cosh (c * x 3 / R), R * Real.cos (x 0 / R) * Real.sinh (c * x 3 / R)]

private lemma jac_PhiHypEta_R {R : ℝ} (hR : R ≠ 0) (c : ℝ) (x : Pt) :
    jac (PhiHypEta R c) x =
      !![Real.cos (x 0 / R) * Real.cos (x 1),
          -(R * Real.sin (x 0 / R) * Real.sin (x 1)), 0, 0;
        Real.cos (x 0 / R) * Real.sin (x 1) * Real.sin (x 2),
          R * Real.sin (x 0 / R) * Real.cos (x 1) * Real.sin (x 2),
          R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2), 0;
        -(Real.sin (x 0 / R) * Real.cosh (c * x 3 / R)), 0, 0,
          c * Real.cos (x 0 / R) * Real.sinh (c * x 3 / R);
        -(Real.sin (x 0 / R) * Real.sinh (c * x 3 / R)), 0, 0,
          c * Real.cos (x 0 / R) * Real.cosh (c * x 3 / R)] := by
  ext i j
  fin_cases i
  · simpa [jac, PhiHypEta, PhiHem] using congrFun (congrFun (jac_PhiHem hR x) 2) j
  · simpa [jac, PhiHypEta, PhiHyp] using congrFun (congrFun (jac_PhiHyp hR c x) 1) j
  · simpa [jac, PhiHypEta, PhiHyp] using congrFun (congrFun (jac_PhiHyp hR c x) 2) j
  · simpa [jac, PhiHypEta, PhiHyp] using congrFun (congrFun (jac_PhiHyp hR c x) 3) j

private lemma jac_PhiHypZeta_R {R : ℝ} (hR : R ≠ 0) (c : ℝ) (x : Pt) :
    jac (PhiHypZeta R c) x =
      !![Real.cos (x 0 / R) * Real.cos (x 1),
          -(R * Real.sin (x 0 / R) * Real.sin (x 1)), 0, 0;
        Real.cos (x 0 / R) * Real.sin (x 1) * Real.cos (x 2),
          R * Real.sin (x 0 / R) * Real.cos (x 1) * Real.cos (x 2),
          -(R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2)), 0;
        -(Real.sin (x 0 / R) * Real.cosh (c * x 3 / R)), 0, 0,
          c * Real.cos (x 0 / R) * Real.sinh (c * x 3 / R);
        -(Real.sin (x 0 / R) * Real.sinh (c * x 3 / R)), 0, 0,
          c * Real.cos (x 0 / R) * Real.cosh (c * x 3 / R)] := by
  ext i j
  fin_cases i
  · simpa [jac, PhiHypZeta, PhiHem] using congrFun (congrFun (jac_PhiHem hR x) 2) j
  · simpa [jac, PhiHypZeta, PhiHyp] using congrFun (congrFun (jac_PhiHyp hR c x) 0) j
  · simpa [jac, PhiHypZeta, PhiHyp] using congrFun (congrFun (jac_PhiHyp hR c x) 2) j
  · simpa [jac, PhiHypZeta, PhiHyp] using congrFun (congrFun (jac_PhiHyp hR c x) 3) j

private lemma sHyp_PhiHypEta_R (R c : ℝ) (x : Pt) :
    sHyp R (PhiHypEta R c x) =
      (R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2)) ^ 2 := by
  simp only [sHyp, PhiHypEta, Matrix.cons_val]
  linear_combination
    -R ^ 2 * Real.sin_sq_add_cos_sq (x 0 / R) -
    R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin_sq_add_cos_sq (x 1) -
    R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2 * Real.sin_sq_add_cos_sq (x 2) -
    R ^ 2 * Real.cos (x 0 / R) ^ 2 * Real.cosh_sq (c * x 3 / R)

private lemma sHyp_PhiHypZeta_R (R c : ℝ) (x : Pt) :
    sHyp R (PhiHypZeta R c x) =
      (R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 := by
  simp only [sHyp, PhiHypZeta, Matrix.cons_val]
  linear_combination
    -R ^ 2 * Real.sin_sq_add_cos_sq (x 0 / R) -
    R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin_sq_add_cos_sq (x 1) -
    R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2 * Real.sin_sq_add_cos_sq (x 2) -
    R ^ 2 * Real.cos (x 0 / R) ^ 2 * Real.cosh_sq (c * x 3 / R)

private lemma pullG_gHyp_of_completion_R (R c : ℝ) (Φ : Pt → Pt) (x : Pt)
    (q : ℝ) (v : Fin 4 → ℝ) (hq : q ≠ 0) (hs : sHyp R (Φ x) = q ^ 2)
    (hn : ∀ μ, (∑ a, sgn a * Φ x a * jac Φ x a μ) = q * v μ)
    (hm : ∀ μ ν, (∑ a, sgn a * jac Φ x a μ * jac Φ x a ν) - v μ * v ν =
      gDS R c x μ ν) :
    pullG (gHyp R) Φ x = gDS R c x := by
  ext μ ν
  rw [pullG_gHyp_formula, hn, hn, hs, ← hm μ ν]
  arith_congr
  apply (div_eq_iff (pow_ne_zero 2 hq)).2
  ring

/-- The substitution solved for η carries `gHyp` back to (2) wherever sin(r/R) sin ψ cos θ ≠ 0. -/
theorem pull_PhiHypEta {R c : ℝ} (hR : 0 < R) {x : Pt}
    (hx : Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2) ≠ 0) :
    0 < sHyp R (PhiHypEta R c x) ∧ pullG (gHyp R) (PhiHypEta R c) x = gDS R c x := by
  have hq : R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2) ≠ 0 := by
    simpa only [mul_assoc] using mul_ne_zero hR.ne' hx
  have hs := sHyp_PhiHypEta_R R c x
  refine ⟨by rw [hs]; exact sq_pos_of_ne_zero hq, ?_⟩
  apply pullG_gHyp_of_completion_R R c (PhiHypEta R c) x _
    ![Real.cos (x 0 / R) * Real.sin (x 1) * Real.cos (x 2),
      R * Real.sin (x 0 / R) * Real.cos (x 1) * Real.cos (x 2),
      -(R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2)), 0] hq hs
  · intro μ
    rw [jac_PhiHypEta_R hR.ne']
    fin_cases μ <;> simp [Fin.sum_univ_four, PhiHypEta, sgn] <;>
      ring_nf <;> simp only [Real.cos_sq', Real.cosh_sq] <;> ring
  · intro μ ν
    rw [jac_PhiHypEta_R hR.ne']
    fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_four, sgn, gDS] <;>
      ring_nf <;> simp only [Real.cos_sq', Real.cosh_sq] <;> ring

/-- The substitution solved for ζ carries `gHyp` back to (2) wherever sin(r/R) sin ψ sin θ ≠ 0. -/
theorem pull_PhiHypZeta {R c : ℝ} (hR : 0 < R) {x : Pt}
    (hx : Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2) ≠ 0) :
    0 < sHyp R (PhiHypZeta R c x) ∧ pullG (gHyp R) (PhiHypZeta R c) x = gDS R c x := by
  have hq : R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2) ≠ 0 := by
    simpa only [mul_assoc] using mul_ne_zero hR.ne' hx
  have hs := sHyp_PhiHypZeta_R R c x
  refine ⟨by rw [hs]; exact sq_pos_of_ne_zero hq, ?_⟩
  apply pullG_gHyp_of_completion_R R c (PhiHypZeta R c) x _
    ![Real.cos (x 0 / R) * Real.sin (x 1) * Real.sin (x 2),
      R * Real.sin (x 0 / R) * Real.cos (x 1) * Real.sin (x 2),
      R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2), 0] hq hs
  · intro μ
    rw [jac_PhiHypZeta_R hR.ne']
    fin_cases μ <;> simp [Fin.sum_univ_four, PhiHypZeta, sgn] <;>
      ring_nf <;> simp only [Real.cos_sq', Real.cosh_sq] <;> ring
  · intro μ ν
    rw [jac_PhiHypZeta_R hR.ne']
    fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_four, sgn, gDS] <;>
      ring_nf <;> simp only [Real.cos_sq', Real.cosh_sq] <;> ring

/-- Every point of the surface r = πR/2: for all ψ, θ, t there are one of the three substitutions Φ and a point p of
the quasi-sphere chart (sHyp p > 0) such that Φ(r, ψ, θ, t) → p as r increases to πR/2, and Φ carries `gHyp` back to
(2) at every point near (πR/2, ψ, θ, t). With `eqEcht` (i), the field there is regular and solves (1) with λ = 3/R²
and T = 0. -/
theorem eqEcht_surface {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (ψ θ t : ℝ) :
    ∃ Φ ∈ ({PhiHyp R c, PhiHypEta R c, PhiHypZeta R c} : Set (Pt → Pt)), ∃ p : Pt, 0 < sHyp R p
      ∧ Tendsto (fun r => Φ (ptDS r ψ θ t)) (nhdsWithin (Real.pi * R / 2) (Set.Iio (Real.pi * R / 2))) (nhds p)
      ∧ ∀ᶠ x in nhds (ptDS (Real.pi * R / 2) ψ θ t), pullG (gHyp R) Φ x = gDS R c x := by
  have he : Real.pi * R / 2 / R = Real.pi / 2 := by field_simp
  have hchart (Φ : Pt → Pt) (f : Pt → ℝ) (hΦ : Continuous Φ) (hf : Continuous f)
      (h0 : f (ptDS (Real.pi * R / 2) ψ θ t) ≠ 0)
      (hp : ∀ x : Pt, f x ≠ 0 → 0 < sHyp R (Φ x) ∧ pullG (gHyp R) Φ x = gDS R c x) :
      ∃ p : Pt, 0 < sHyp R p
        ∧ Tendsto (fun r => Φ (ptDS r ψ θ t))
          (nhdsWithin (Real.pi * R / 2) (Set.Iio (Real.pi * R / 2))) (nhds p)
        ∧ ∀ᶠ x in nhds (ptDS (Real.pi * R / 2) ψ θ t), pullG (gHyp R) Φ x = gDS R c x := by
    refine ⟨Φ (ptDS (Real.pi * R / 2) ψ θ t), (hp _ h0).1, ?_, ?_⟩
    · have hcont : Continuous (fun r => Φ (ptDS r ψ θ t)) :=
        hΦ.comp (by unfold ptDS; fun_prop)
      exact (hcont.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [hf.continuousAt.eventually_ne h0] with x hx
      exact (hp x hx).2
  by_cases hψ : Real.cos ψ ≠ 0
  · refine ⟨PhiHyp R c, by simp, ?_⟩
    refine hchart (PhiHyp R c) (fun x => Real.sin (x 0 / R) * Real.cos (x 1))
      (continuous_PhiHyp R c) (by fun_prop) ?_ (eqEcht R c hR hc).2.1
    simpa [ptDS, he] using hψ
  · have hsinψ : Real.sin ψ ≠ 0 := by
      intro hs
      have hunit := Real.sin_sq_add_cos_sq ψ
      rw [not_ne_iff.mp hψ, hs] at hunit
      norm_num at hunit
    by_cases hθ : Real.cos θ ≠ 0
    · refine ⟨PhiHypEta R c, by simp, ?_⟩
      refine hchart (PhiHypEta R c)
        (fun x => Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2))
        (by unfold PhiHypEta; fun_prop) (by fun_prop) ?_
        (fun _ hx => pull_PhiHypEta hR hx)
      simpa [ptDS, he] using mul_ne_zero hsinψ hθ
    · have hsinθ : Real.sin θ ≠ 0 := by
        intro hs
        have hunit := Real.sin_sq_add_cos_sq θ
        rw [not_ne_iff.mp hθ, hs] at hunit
        norm_num at hunit
      refine ⟨PhiHypZeta R c, by simp, ?_⟩
      refine hchart (PhiHypZeta R c)
        (fun x => Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2))
        (by unfold PhiHypZeta; fun_prop) (by fun_prop) ?_
        (fun _ hx => pull_PhiHypZeta hR hx)
      simpa [ptDS, he] using mul_ne_zero hsinψ hsinθ

end Einstein1918.DeSitter
