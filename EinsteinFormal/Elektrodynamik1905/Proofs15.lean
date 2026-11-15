import EinsteinFormal.Elektrodynamik1905.Statements15
import EinsteinFormal.Elektrodynamik1905.Proofs12
import EinsteinFormal.Elektrodynamik1905.Proofs13
import EinsteinFormal.Nov1915.Proofs

/-!
# Proofs of the statements for § 6 of *Zur Elektrodynamik bewegter Körper* (1905)

Proves `EinsteinFormal.Elektrodynamik1905.Statements15`:
* p. 907: `MaxwellHertz` is the six printed rows by definition; the chain rule through the inverse transformation,
  `pd_ink`: `ink V v F = F ∘ lorentz V (−v)` with `lorentz V (−v)` linear, so ∂/∂q_c of the referred field is the
  derivative of F at `lorentz V (−v) q` in the direction `lorentz V (−v) e_c`, which is (β, 0, 0, βv/V²) for ξ and
  (βv, 0, 0, β) for τ; with it each row of the transformed system is a linear combination of the six rows of K and
  the two divergence equations at the corresponding point (the X row needs div E, the L row div H, the other four
  only their own row of K), with β² = V²/(V² − v²);
* p. 908: the six components of `prime ψ V v …` are the printed lines by unfolding, and the k-system for them is the
  transformed system times ψ;
* p. 909: the rule at −v after the rule at v multiplies every value by ψ(v)ψ(−v), since β²(1 − (v/V)²) = 1
  (`fieldT_double`), which gives the solved system, the double rule and ψ(v)ψ(−v) = 1 from the identity of the two
  inverses (the X component of the unit value); the footnote's Y′ values and the equivalence with ψ(−v) = ψ(v) by
  cancelling β(v/V)N ≠ 0; ψ(v)² = 1 from the two relations, the rule at v = 0 as the scalar ψ(0), and ψ(v) = 1 on
  (−V, V) for a continuous ψ with ψ(0) = 1 by the intermediate value theorem (a value −1 would force a zero of ψ);
  the final fields are the p. 908 lines at ψ = 1.

Unprinted remarks:
`curl_not_div` (the six rows of p. 907 do not imply the divergence equations: X = x), `maxwellHertz_satisfiable`
(the plane wave Z = sin(x − Vt), M = −sin(x − Vt) satisfies the hypotheses), `primed_divFree` (the fields of k at
ψ = 1 are divergence-free in k), `prime6_inverse` (the rule at −v undoes the rule at v), `transformed_converse`
(the converse of "äquivalent", p. 908: the equations of K from those of k, `Eq908Primed` at −v), `psi_one_of_pos`
(the sign form of ψ(v) = 1, leg 12's `Eq902One` for ψ), `psi_neg_one` (ψ ≡ −1 satisfies the two relations,
leg 12's `phi_neg_one`) and `psi_even_of_symmetry` (the footnote's symmetry for every v ≠ 0 gives ψ(−v) = ψ(v) for
every |v| < V, the display of p. 909 as the print concludes it).
-/


namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-! ## p. 907, the predicate; p. 909, the inverse rule, the footnote, the sign (proved here) -/

/-! ### p. 907: the Maxwell–Hertz equations for K, the predicate displayed -/

theorem eq907Maxwell : Eq907Maxwell := by
  intro V X Y Z L M N
  exact Iff.rfl

/-! ### p. 909: the inverse of the rule of p. 908, the footnote, the sign of ψ -/

/-- β²(1 − (v/V)²) = 1 for |v| < V, the identity behind every inverse of the rule of p. 908. -/
theorem beta_sq_mul {V v : ℝ} (hv : |v| < V) : beta V v ^ 2 * (1 - (v / V) ^ 2) = 1 := by
  have hV0 : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  have hsq : V ^ 2 - v ^ 2 ≠ 0 := ne_of_gt (sq_sub_sq_pos hv)
  rw [beta_sq hv]
  field_simp

/-- The rule of p. 908 at −v with ψm after the rule at v with ψp multiplies every value by ψp·ψm. -/
theorem fieldT_double {V v : ℝ} (hv : |v| < V) (ψp ψm : ℝ) (F : Fin 6 → ℝ) :
    fieldT ψm V (-v) (fieldT ψp V v F) = fun i => ψp * ψm * F i := by
  have hkey := beta_sq_mul hv
  have hbn : beta V (-v) = beta V v := beta_neg V v
  funext i
  fin_cases i <;> simp [fieldT, hbn]
  · ring
  · linear_combination (ψp * ψm * F 1) * hkey
  · linear_combination (ψp * ψm * F 2) * hkey
  · ring
  · linear_combination (ψp * ψm * F 4) * hkey
  · linear_combination (ψp * ψm * F 5) * hkey

theorem eq909Inverse : Eq909Inverse := by
  intro V v ψp ψm hv hψ
  have hvn : |-v| < V := by rwa [abs_neg]
  refine ⟨?_, fieldT_double hv ψp ψm, ?_⟩
  · intro F G
    constructor
    · rintro rfl
      rw [fieldT_double hv]
      funext i
      field_simp
    · rintro rfl
      have h := fieldT_double hvn (1 / ψp) ψp G
      rw [neg_neg] at h
      rw [h]
      funext i
      field_simp
  · intro h
    have h0 := congrFun (h ![1, 0, 0, 0, 0, 0]) 0
    simp [fieldT] at h0
    field_simp at h0
    linarith

theorem eq909Even : Eq909Even := by
  intro V v N ψ hv hv0 hN
  have hV : 0 < V := V_pos_of_abs_lt hv
  have hb : 0 < beta V v := beta_pos hv
  have hbn : beta V (-v) = beta V v := beta_neg V v
  have h1 : fieldT (ψ v) V v ![0, 0, 0, 0, 0, N] 1 = -(ψ v * beta V v * (v / V) * N) := by
    simp [fieldT]
    ring
  have h2 : fieldT (ψ (-v)) V (-v) ![0, 0, 0, 0, 0, N] 1 = ψ (-v) * beta V v * (v / V) * N := by
    simp [fieldT, hbn]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, neg_neg]
  have hc : beta V v * (v / V) * N ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb.ne' (div_ne_zero hv0 hV.ne')) hN
  constructor
  · intro h
    have h' : (ψ (-v) - ψ v) * (beta V v * (v / V) * N) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · linarith
    · exact absurd h'' hc
  · intro h
    rw [h]

/-- The sign form of "es ist also ψ(v) = 1": with the bare premise 0 < ψ(v), leg 12's `Eq902One` for ψ. -/
theorem psi_one_of_pos : ∀ (ψ : ℝ → ℝ) (v : ℝ), ψ v * ψ (-v) = 1 → ψ v = ψ (-v) → 0 < ψ v → ψ v = 1 :=
  eq902One

/-- ψ ≡ −1 satisfies the two relations of p. 909 (leg 12's `phi_neg_one`, the same statement). -/
theorem psi_neg_one : ∃ ψ : ℝ → ℝ, ∀ v, ψ v * ψ (-v) = 1 ∧ ψ v = ψ (-v) ∧ ψ v ≠ 1 :=
  phi_neg_one

/-! ## pp. 907–909: the chain rule, the transformed system, the fields of k -/

noncomputable def lorentzCLM (V w : ℝ) : Pt →L[ℝ] Pt :=
  ContinuousLinearMap.pi ![
    beta V w • ((ContinuousLinearMap.proj (0 : Fin 4) : Pt →L[ℝ] ℝ) -
      w • (ContinuousLinearMap.proj (3 : Fin 4) : Pt →L[ℝ] ℝ)),
    (ContinuousLinearMap.proj (1 : Fin 4) : Pt →L[ℝ] ℝ),
    (ContinuousLinearMap.proj (2 : Fin 4) : Pt →L[ℝ] ℝ),
    beta V w • ((ContinuousLinearMap.proj (3 : Fin 4) : Pt →L[ℝ] ℝ) -
      (w / V ^ 2) • (ContinuousLinearMap.proj (0 : Fin 4) : Pt →L[ℝ] ℝ))]

theorem lorentzCLM_apply (V w : ℝ) (p : Pt) :
    lorentzCLM V w p = lorentz V w p := by
  funext i
  fin_cases i <;> simp [lorentzCLM, lorentz, lorPhi, smul_eq_mul]

/-- The chain rule through the inverse transformation: for F differentiable at p = `lorentz V (−v) q`, the c-th
partial derivative of the field referred to k is Σ_i (lorentz V (−v) e_c)_i · ∂F/∂p_i at p (the transformation is
linear, so its derivative in the direction e_c is its value on e_c). -/
theorem pd_ink {V v : ℝ} (F : Pt → ℝ) (q : Pt) (hF : DifferentiableAt ℝ F (lorentz V (-v) q)) (c : Fin 4) :
    pd (ink V v F) c q = ∑ i, lorentz V (-v) (Pi.single c 1) i * pd F i (lorentz V (-v) q) := by
  let A := lorentzCLM V (-v)
  have hA : HasFDerivAt (lorentz V (-v)) A q := by
    convert A.hasFDerivAt using 1
    · funext p; exact (lorentzCLM_apply V (-v) p).symm
  have hcomp : HasFDerivAt (ink V v F) ((fderiv ℝ F (lorentz V (-v) q)).comp A) q := by
    change HasFDerivAt (F ∘ lorentz V (-v)) _ q
    exact hF.hasFDerivAt.comp q hA
  rw [pd, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have he : A (Pi.single c 1) =
      ∑ i : Fin 4, (lorentz V (-v) (Pi.single c 1) i) • (Pi.single i (1 : ℝ)) := by
    rw [lorentzCLM_apply]
    exact pi_eq_sum_univ' _
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul, pd]

theorem eq907Chain : Eq907Chain := by
  intro V v F q hv hF
  have hp : ∀ p : Pt, ev (p 0) (p 1) (p 2) (p 3) = p := by
    intro p; funext i; fin_cases i <;> simp [ev]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    change F (lorentz V (-v) (lorentz V v p)) = F p
    have h := (eq902Final V v (p 0) (p 1) (p 2) (p 3) hv).2.2.2.2.2.2
    simpa only [hp p] using congrArg F h
  · rw [pd_ink F q hF 3]
    simp [Fin.sum_univ_four, lorentz, lorPhi, beta_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [pd_ink F q hF 0]
    simp [Fin.sum_univ_four, lorentz, lorPhi, beta_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [pd_ink F q hF 1]
    simp [Fin.sum_univ_four, lorentz, lorPhi, beta_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [pd_ink F q hF 2]
    simp [Fin.sum_univ_four, lorentz, lorPhi, beta_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one]

theorem ink_differentiableAt {V v : ℝ} {F : Pt → ℝ} (q : Pt)
    (hF : DifferentiableAt ℝ F (lorentz V (-v) q)) :
    DifferentiableAt ℝ (ink V v F) q := by
  have hA : DifferentiableAt ℝ (lorentz V (-v)) q := by
    convert (lorentzCLM V (-v)).differentiableAt using 1
    funext p; exact (lorentzCLM_apply V (-v) p).symm
  change DifferentiableAt ℝ (F ∘ lorentz V (-v)) q
  exact hF.comp q hA

theorem ink_differentiable {V v : ℝ} {F : Pt → ℝ}
    (hF : Differentiable ℝ F) : Differentiable ℝ (ink V v F) := by
  intro q
  exact ink_differentiableAt q (hF _)

theorem pd_mix_sub {V v : ℝ} {A B : Pt → ℝ} (q : Pt)
    (hA : DifferentiableAt ℝ A (lorentz V (-v) q))
    (hB : DifferentiableAt ℝ B (lorentz V (-v) q)) (c : Fin 4) :
    pd (fun r => beta V v * (ink V v A r - v / V * ink V v B r)) c q =
      beta V v * (pd (ink V v A) c q - v / V * pd (ink V v B) c q) := by
  have hAB : DifferentiableAt ℝ
      (fun r => ink V v A r - v / V * ink V v B r) q :=
    (ink_differentiableAt q hA).sub ((ink_differentiableAt q hB).const_mul _)
  rw [Einstein1915.Nov4.pd_const_mul hAB,
    Einstein1915.Nov4.pd_sub (ink_differentiableAt q hA)
      ((ink_differentiableAt q hB).const_mul _),
    Einstein1915.Nov4.pd_const_mul (ink_differentiableAt q hB)]

theorem pd_mix_add {V v : ℝ} {A B : Pt → ℝ} (q : Pt)
    (hA : DifferentiableAt ℝ A (lorentz V (-v) q))
    (hB : DifferentiableAt ℝ B (lorentz V (-v) q)) (c : Fin 4) :
    pd (fun r => beta V v * (ink V v A r + v / V * ink V v B r)) c q =
      beta V v * (pd (ink V v A) c q + v / V * pd (ink V v B) c q) := by
  have hAB : DifferentiableAt ℝ
      (fun r => ink V v A r + v / V * ink V v B r) q :=
    (ink_differentiableAt q hA).add ((ink_differentiableAt q hB).const_mul _)
  rw [Einstein1915.Nov4.pd_const_mul hAB,
    Einstein1915.Nov4.pd_add (ink_differentiableAt q hA)
      ((ink_differentiableAt q hB).const_mul _),
    Einstein1915.Nov4.pd_const_mul (ink_differentiableAt q hB)]

theorem pd_ink3 {V v : ℝ} (F : Pt → ℝ) (q : Pt) (hv : |v| < V)
    (hF : DifferentiableAt ℝ F (lorentz V (-v) q)) :
    pd (ink V v F) 3 q = beta V v *
      (pd F 3 (lorentz V (-v) q) + v * pd F 0 (lorentz V (-v) q)) :=
  (eq907Chain V v F q hv hF).2.1

theorem pd_ink0 {V v : ℝ} (F : Pt → ℝ) (q : Pt) (hv : |v| < V)
    (hF : DifferentiableAt ℝ F (lorentz V (-v) q)) :
    pd (ink V v F) 0 q = beta V v *
      (pd F 0 (lorentz V (-v) q) + v / V ^ 2 * pd F 3 (lorentz V (-v) q)) :=
  (eq907Chain V v F q hv hF).2.2.1

theorem pd_ink1 {V v : ℝ} (F : Pt → ℝ) (q : Pt) (hv : |v| < V)
    (hF : DifferentiableAt ℝ F (lorentz V (-v) q)) :
    pd (ink V v F) 1 q = pd F 1 (lorentz V (-v) q) :=
  (eq907Chain V v F q hv hF).2.2.2.1

theorem pd_ink2 {V v : ℝ} (F : Pt → ℝ) (q : Pt) (hv : |v| < V)
    (hF : DifferentiableAt ℝ F (lorentz V (-v) q)) :
    pd (ink V v F) 2 q = pd F 2 (lorentz V (-v) q) :=
  (eq907Chain V v F q hv hF).2.2.2.2

theorem eq907Transformed : Eq907Transformed := by
  intro V v X Y Z L M N hv hd hM hE hH q
  let p := lorentz V (-v) q
  obtain ⟨hX, hY, hZ, hL, hM', hN⟩ := hd
  have hXp := hX.differentiableAt (x := p)
  have hYp := hY.differentiableAt (x := p)
  have hZp := hZ.differentiableAt (x := p)
  have hLp := hL.differentiableAt (x := p)
  have hMp := hM'.differentiableAt (x := p)
  have hNp := hN.differentiableAt (x := p)
  have dYN (c : Fin 4) := pd_mix_sub q hYp hNp c
  have dNZ (c : Fin 4) := pd_mix_sub q hNp hYp c
  have dZM (c : Fin 4) := pd_mix_add q hZp hMp c
  have dMZ (c : Fin 4) := pd_mix_add q hMp hZp c
  have k := hM p
  have e := hE p
  have b := hH p
  have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
  have hD : V ^ 2 - v ^ 2 ≠ 0 := (sq_sub_sq_pos hv).ne'
  have hβ := beta_sq hv
  have hb : beta V v ^ 2 * (V ^ 2 - v ^ 2) = V ^ 2 := by
    rw [hβ]
    field_simp
  simp only [dYN, dNZ, dZM, dMZ]
  simp only [pd_ink1 X q hv hXp,
    pd_ink2 X q hv hXp, pd_ink3 X q hv hXp,
    pd_ink0 Y q hv hYp, pd_ink1 Y q hv hYp,
    pd_ink2 Y q hv hYp, pd_ink3 Y q hv hYp,
    pd_ink0 Z q hv hZp, pd_ink1 Z q hv hZp,
    pd_ink2 Z q hv hZp, pd_ink3 Z q hv hZp,
    pd_ink1 L q hv hLp,
    pd_ink2 L q hv hLp, pd_ink3 L q hv hLp,
    pd_ink0 M q hv hMp, pd_ink1 M q hv hMp,
    pd_ink2 M q hv hMp, pd_ink3 M q hv hMp,
    pd_ink0 N q hv hNp, pd_ink1 N q hv hNp,
    pd_ink2 N q hv hNp, pd_ink3 N q hv hNp]
  dsimp only [p] at k e b
  have kY := k.2.2.1
  have kZ := k.2.2.2.2.1
  have kM := k.2.2.2.1
  have kN := k.2.2.2.2.2
  field_simp [hV] at kY kZ kM kN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · linear_combination (beta V v) * k.1 + (beta V v * v / V) * e
  · field_simp [hV]
    linear_combination V ^ 2 * kY +
      (pd Y 3 p + V * pd N 0 p) * hb
  · field_simp [hV]
    linear_combination V ^ 2 * kZ +
      (pd Z 3 p - V * pd M 0 p) * hb
  · linear_combination (beta V v) * k.2.1 + (beta V v * v / V) * b
  · field_simp [hV]
    linear_combination V ^ 2 * kM +
      (pd M 3 p - V * pd Z 0 p) * hb
  · field_simp [hV]
    linear_combination V ^ 2 * kN +
      (pd N 3 p + V * pd Y 0 p) * hb

theorem maxwell_const_mul {V ψ : ℝ} {A B C D E F : Pt → ℝ}
    (hd : Differentiable6 A B C D E F)
    (h : MaxwellHertz V A B C D E F) :
    MaxwellHertz V (fun q => ψ * A q) (fun q => ψ * B q)
      (fun q => ψ * C q) (fun q => ψ * D q)
      (fun q => ψ * E q) (fun q => ψ * F q) := by
  intro q
  rcases hd with ⟨hA, hB, hC, hD, hE, hF⟩
  have k := h q
  simp only [Einstein1915.Nov4.pd_const_mul (hA q) ψ,
    Einstein1915.Nov4.pd_const_mul (hB q) ψ,
    Einstein1915.Nov4.pd_const_mul (hC q) ψ,
    Einstein1915.Nov4.pd_const_mul (hD q) ψ,
    Einstein1915.Nov4.pd_const_mul (hE q) ψ,
    Einstein1915.Nov4.pd_const_mul (hF q) ψ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination ψ * k.1
  · linear_combination ψ * k.2.1
  · linear_combination ψ * k.2.2.1
  · linear_combination ψ * k.2.2.2.1
  · linear_combination ψ * k.2.2.2.2.1
  · linear_combination ψ * k.2.2.2.2.2

theorem eq908Primed : Eq908Primed := by
  intro V v ψ X Y Z L M N hv
  refine ⟨?_, ?_⟩
  · intro q
    simp [prime, prime6, fieldT, vals, ink]
  · intro hd hM hE hH
    let A : Pt → ℝ := ink V v X
    let B : Pt → ℝ := fun q => beta V v * (ink V v Y q - v / V * ink V v N q)
    let C : Pt → ℝ := fun q => beta V v * (ink V v Z q + v / V * ink V v M q)
    let D : Pt → ℝ := ink V v L
    let E : Pt → ℝ := fun q => beta V v * (ink V v M q + v / V * ink V v Z q)
    let F : Pt → ℝ := fun q => beta V v * (ink V v N q - v / V * ink V v Y q)
    rcases hd with ⟨hX, hY, hZ, hL, hM', hN⟩
    have iX : Differentiable ℝ (ink V v X) := ink_differentiable hX
    have iY : Differentiable ℝ (ink V v Y) := ink_differentiable hY
    have iZ : Differentiable ℝ (ink V v Z) := ink_differentiable hZ
    have iL : Differentiable ℝ (ink V v L) := ink_differentiable hL
    have iM : Differentiable ℝ (ink V v M) := ink_differentiable hM'
    have iN : Differentiable ℝ (ink V v N) := ink_differentiable hN
    have hdG : Differentiable6 A B C D E F := by
      exact ⟨iX, (iY.sub (iN.const_mul _)).const_mul _,
        (iZ.add (iM.const_mul _)).const_mul _, iL,
        (iM.add (iZ.const_mul _)).const_mul _,
        (iN.sub (iY.const_mul _)).const_mul _⟩
    have hT := eq907Transformed V v X Y Z L M N hv
      ⟨hX, hY, hZ, hL, hM', hN⟩ hM hE hH
    have hG : MaxwellHertz V A B C D E F := by
      intro q
      rcases hT q with ⟨h1, h2, h3, h4, h5, h6, _⟩
      exact ⟨h1, h4, h2, h5, h3, h6⟩
    have hs := maxwell_const_mul (ψ := ψ) hdG hG
    have fA : (fun q => prime ψ V v X Y Z L M N q 0) =
        (fun q => ψ * A q) := by
      funext q; simp [prime, prime6, fieldT, vals, A, ink]
    have fB : (fun q => prime ψ V v X Y Z L M N q 1) =
        (fun q => ψ * B q) := by
      funext q; simp [prime, prime6, fieldT, vals, B, ink, mul_assoc]
    have fC : (fun q => prime ψ V v X Y Z L M N q 2) =
        (fun q => ψ * C q) := by
      funext q; simp [prime, prime6, fieldT, vals, C, ink, mul_assoc]
    have fD : (fun q => prime ψ V v X Y Z L M N q 3) =
        (fun q => ψ * D q) := by
      funext q; simp [prime, prime6, fieldT, vals, D, ink]
    have fE : (fun q => prime ψ V v X Y Z L M N q 4) =
        (fun q => ψ * E q) := by
      funext q; simp [prime, prime6, fieldT, vals, E, ink, mul_assoc]
    have fF : (fun q => prime ψ V v X Y Z L M N q 5) =
        (fun q => ψ * F q) := by
      funext q; simp [prime, prime6, fieldT, vals, F, ink, mul_assoc]
    change MaxwellHertz V (fun q => prime ψ V v X Y Z L M N q 0)
      (fun q => prime ψ V v X Y Z L M N q 1)
      (fun q => prime ψ V v X Y Z L M N q 2)
      (fun q => prime ψ V v X Y Z L M N q 3)
      (fun q => prime ψ V v X Y Z L M N q 4)
      (fun q => prime ψ V v X Y Z L M N q 5)
    rw [fA, fB, fC, fD, fE, fF]
    exact hs

theorem eq909Final : Eq909Final := by
  intro V v X Y Z L M N hv
  refine ⟨?_, ?_⟩
  · intro q
    simp [prime, prime6, fieldT, vals, ink]
  · intro hd hM hE hH
    have hT := eq907Transformed V v X Y Z L M N hv hd hM hE hH
    have fX : (fun r => prime 1 V v X Y Z L M N r 0) = ink V v X := by
      funext r; simp [prime, prime6, fieldT, vals, ink]
    have fL : (fun r => prime 1 V v X Y Z L M N r 3) = ink V v L := by
      funext r; simp [prime, prime6, fieldT, vals, ink]
    have fY : (fun r => prime 1 V v X Y Z L M N r 1) =
        (fun r => beta V v * (ink V v Y r - v / V * ink V v N r)) := by
      funext r; simp [prime, prime6, fieldT, vals, ink]
    have fM : (fun r => prime 1 V v X Y Z L M N r 4) =
        (fun r => beta V v * (ink V v M r + v / V * ink V v Z r)) := by
      funext r; simp [prime, prime6, fieldT, vals, ink]
    have fZ : (fun r => prime 1 V v X Y Z L M N r 2) =
        (fun r => beta V v * (ink V v Z r + v / V * ink V v M r)) := by
      funext r; simp [prime, prime6, fieldT, vals, ink]
    have fN : (fun r => prime 1 V v X Y Z L M N r 5) =
        (fun r => beta V v * (ink V v N r - v / V * ink V v Y r)) := by
      funext r; simp [prime, prime6, fieldT, vals, ink]
    change MaxwellHertz V (fun q => prime 1 V v X Y Z L M N q 0)
      (fun q => prime 1 V v X Y Z L M N q 1)
      (fun q => prime 1 V v X Y Z L M N q 2)
      (fun q => prime 1 V v X Y Z L M N q 3)
      (fun q => prime 1 V v X Y Z L M N q 4)
      (fun q => prime 1 V v X Y Z L M N q 5)
    rw [fX, fY, fZ, fL, fM, fN]
    intro q
    have h := hT q
    rcases h with ⟨h1, h2, h3, h4, h5, h6, _⟩
    exact ⟨h1, h4, h2, h5, h3, h6⟩

/-- The fields of k at ψ = 1 are divergence-free in k (unprinted; the k-divergences are combinations of the two
divergences and the six rows of K at the corresponding point). -/
theorem primed_divFree {V v : ℝ} (hv : |v| < V) {X Y Z L M N : Pt → ℝ} (hd : Differentiable6 X Y Z L M N)
    (hM : MaxwellHertz V X Y Z L M N) (hE : DivFree X Y Z) (hH : DivFree L M N) :
    DivFree6 (prime 1 V v X Y Z L M N) := by
  have hf := (eq909Final V v X Y Z L M N hv).1
  have fX : (fun q => prime 1 V v X Y Z L M N q 0) = ink V v X := by
    funext q; exact (hf q).1
  have fL : (fun q => prime 1 V v X Y Z L M N q 3) = ink V v L := by
    funext q; exact (hf q).2.1
  have fY : (fun q => prime 1 V v X Y Z L M N q 1) =
      (fun q => beta V v * (ink V v Y q - v / V * ink V v N q)) := by
    funext q; exact (hf q).2.2.1
  have fM : (fun q => prime 1 V v X Y Z L M N q 4) =
      (fun q => beta V v * (ink V v M q + v / V * ink V v Z q)) := by
    funext q; exact (hf q).2.2.2.1
  have fZ : (fun q => prime 1 V v X Y Z L M N q 2) =
      (fun q => beta V v * (ink V v Z q + v / V * ink V v M q)) := by
    funext q; exact (hf q).2.2.2.2.1
  have fN : (fun q => prime 1 V v X Y Z L M N q 5) =
      (fun q => beta V v * (ink V v N q - v / V * ink V v Y q)) := by
    funext q; exact (hf q).2.2.2.2.2
  change DivFree (fun q => prime 1 V v X Y Z L M N q 0)
    (fun q => prime 1 V v X Y Z L M N q 1)
    (fun q => prime 1 V v X Y Z L M N q 2) ∧
    DivFree (fun q => prime 1 V v X Y Z L M N q 3)
    (fun q => prime 1 V v X Y Z L M N q 4)
    (fun q => prime 1 V v X Y Z L M N q 5)
  rw [fX, fY, fZ, fL, fM, fN]
  rcases hd with ⟨hX, hY, hZ, hL, hM', hN⟩
  constructor
  · intro q
    let p := lorentz V (-v) q
    have hXp := hX.differentiableAt (x := p)
    have hYp := hY.differentiableAt (x := p)
    have hZp := hZ.differentiableAt (x := p)
    have hMp := hM'.differentiableAt (x := p)
    have hNp := hN.differentiableAt (x := p)
    rw [pd_ink0 X q hv hXp, pd_mix_sub q hYp hNp 1,
      pd_mix_add q hZp hMp 2, pd_ink1 Y q hv hYp,
      pd_ink1 N q hv hNp, pd_ink2 Z q hv hZp,
      pd_ink2 M q hv hMp]
    have k := (hM p).1
    have e := hE p
    dsimp only [p] at k e
    linear_combination beta V v * e + (beta V v * v / V) * k
  · intro q
    let p := lorentz V (-v) q
    have hLp := hL.differentiableAt (x := p)
    have hYp := hY.differentiableAt (x := p)
    have hZp := hZ.differentiableAt (x := p)
    have hMp := hM'.differentiableAt (x := p)
    have hNp := hN.differentiableAt (x := p)
    rw [pd_ink0 L q hv hLp, pd_mix_add q hMp hZp 1,
      pd_mix_sub q hNp hYp 2, pd_ink1 M q hv hMp,
      pd_ink1 Z q hv hZp, pd_ink2 N q hv hNp,
      pd_ink2 Y q hv hYp]
    have k := (hM p).2.1
    have b := hH p
    dsimp only [p] at k b
    linear_combination beta V v * b + (beta V v * v / V) * k

/-! ## p. 908, the converse; the two witnesses; p. 909, ψ(v) = 1 -/

open Einstein1915.Nov4 (Pt pd pd_const pd_neg)

/-- The rule of p. 908 at −v with ψ = 1 undoes the rule at v: `prime6 1 V (−v) (prime6 1 V v E) = E` for |v| < V
(the values: `fieldT 1 V (-v) (fieldT 1 V v F) = F` since β²(1 − (v/V)²) = 1; the points: `lorentz V v` after
`lorentz V (-v)` is the identity). -/
theorem prime6_inverse {V v : ℝ} (hv : |v| < V) (E : Pt → Fin 6 → ℝ) :
    prime6 1 V (-v) (prime6 1 V v E) = E := by
  have hV : V ≠ 0 := ne_of_gt (V_pos_of_abs_lt hv)
  have hden : V ^ 2 - v ^ 2 ≠ 0 := ne_of_gt (sq_sub_sq_pos hv)
  have hb : beta V v ^ 2 * (1 - (v / V) ^ 2) = 1 := by
    rw [beta_sq hv]
    field_simp
  have hpoint (q : Pt) : lorentz V (-v) (lorentz V v q) = q := by
    have hp : ev (q 0) (q 1) (q 2) (q 3) = q := by
      funext i
      fin_cases i <;> simp [ev]
    have h := (eq902Final V v (q 0) (q 1) (q 2) (q 3) hv).2.2.2.2.2.2
    simpa only [hp] using h
  have hvalSub (a b : ℝ) :
      beta V v * (beta V v * (a - v / V * b) +
        v / V * (beta V v * (b - v / V * a))) = a := by
    calc
      _ = beta V v ^ 2 * (1 - (v / V) ^ 2) * a := by ring
      _ = a := by rw [hb]; ring
  have hvalAdd (a b : ℝ) :
      beta V v * (beta V v * (a + v / V * b) -
        v / V * (beta V v * (b + v / V * a))) = a := by
    calc
      _ = beta V v ^ 2 * (1 - (v / V) ^ 2) * a := by ring
      _ = a := by rw [hb]; ring
  funext q i
  fin_cases i <;> simp [prime6, fieldT, hpoint, beta_neg, neg_div]
  · convert hvalSub (E q 1) (E q 5) using 1
  · convert hvalAdd (E q 2) (E q 4) using 1
  · convert hvalAdd (E q 4) (E q 2) using 1
  · convert hvalSub (E q 5) (E q 1) using 1

/-- The six components of `prime6 ψ V v E` are differentiable when those of E are (compositions with the linear
`lorentz V (-v)` and linear combinations). -/
theorem prime6_differentiable {V v ψ : ℝ} (E : Pt → Fin 6 → ℝ) (hd : ∀ i, Differentiable ℝ (fun q => E q i))
    (i : Fin 6) : Differentiable ℝ (fun q => prime6 ψ V v E q i) := by
  have hLor : Differentiable ℝ (lorentz V (-v)) := by
    apply differentiable_pi.mpr
    intro j
    fin_cases j <;> simp [lorentz, lorPhi] <;> fun_prop
  have hE (j : Fin 6) : Differentiable ℝ (fun q => E (lorentz V (-v) q) j) :=
    (hd j).comp hLor
  fin_cases i
  · simpa [prime6, fieldT] using (hE 0).const_mul ψ
  · simpa [prime6, fieldT] using
      ((hE 1).sub ((hE 5).const_mul (v / V))).const_mul (ψ * beta V v)
  · simpa [prime6, fieldT] using
      ((hE 2).add ((hE 4).const_mul (v / V))).const_mul (ψ * beta V v)
  · simpa [prime6, fieldT] using (hE 3).const_mul ψ
  · simpa [prime6, fieldT] using
      ((hE 4).add ((hE 2).const_mul (v / V))).const_mul (ψ * beta V v)
  · simpa [prime6, fieldT] using
      ((hE 5).sub ((hE 1).const_mul (v / V))).const_mul (ψ * beta V v)

/-- "Äquivalent" (p. 908), the converse direction, from `Eq908Primed` (taken as a hypothesis here; it is proved in
another task) at −v: if six differentiable fields of k satisfy the Maxwell–Hertz equations and both divergence
equations in k, then the fields of K obtained from them by the rule of p. 908 at −v with ψ = 1 satisfy the
Maxwell–Hertz equations in K. (`prime ψ V v X Y Z L M N = prime6 ψ V v (vals X Y Z L M N)`, and
`vals (fun q => E q 0) … (fun q => E q 5) = E`.) -/
theorem transformed_converse_of (h : Eq908Primed) {V v : ℝ} (hv : |v| < V) (E : Pt → Fin 6 → ℝ)
    (hd : ∀ i, Differentiable ℝ (fun q => E q i)) (hM : MaxwellHertz6 V E) (hD : DivFree6 E) :
    MaxwellHertz6 V (prime6 1 V (-v) E) := by
  have hv' : |-v| < V := by simpa using hv
  have he : vals (fun q => E q 0) (fun q => E q 1) (fun q => E q 2)
      (fun q => E q 3) (fun q => E q 4) (fun q => E q 5) = E := by
    funext q i
    fin_cases i <;> simp [vals]
  have hout := (h V (-v) 1 (fun q => E q 0) (fun q => E q 1)
    (fun q => E q 2) (fun q => E q 3) (fun q => E q 4) (fun q => E q 5) hv').2
    (show Differentiable6 (fun q => E q 0) (fun q => E q 1) (fun q => E q 2)
      (fun q => E q 3) (fun q => E q 4) (fun q => E q 5) from
      ⟨hd 0, hd 1, hd 2, hd 3, hd 4, hd 5⟩) hM hD.1 hD.2
  simpa only [prime, he, neg_neg] using hout

/-- The six printed rows of p. 907 do not contain the divergence equations: X = x, the other five fields 0,
satisfies the six rows (every time derivative and every curl component is 0) and has ∂X/∂x = 1. -/
theorem curl_not_div (V : ℝ) :
    MaxwellHertz V (fun p => p 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      ∧ ¬ DivFree (fun p => p 0) (fun _ => 0) (fun _ => 0) := by
  have hp (i : Fin 4) (p : Pt) :
      pd (fun q : Pt => q 0) i p = if i = 0 then 1 else 0 := by
    let c : Fin 4 → ℝ := Pi.single 0 1
    have hf : (fun q : Pt => q 0) =
        (fun q : Pt => (∑ j, c j * q j) + 0) := by
      funext q
      simp [c, Pi.single_apply, Finset.sum_ite_eq']
    rw [hf, pd_affine]
    simp [c, Pi.single_apply]
  constructor
  · intro p
    simp [pd_const, hp]
  · intro h
    have h0 := h (fun _ : Fin 4 => 0)
    simp [pd_const, hp] at h0

/-- The hypotheses of the leg are consistent: the plane wave Z = sin(x − Vt), M = −sin(x − Vt), X = Y = L = N = 0
satisfies the six Maxwell–Hertz equations and both divergence equations for every V ≠ 0 (the wave of p. 910 in a
special case). -/
theorem maxwellHertz_satisfiable (V : ℝ) (hV : V ≠ 0) :
    MaxwellHertz V (fun _ => 0) (fun _ => 0) (fun p => Real.sin (p 0 - V * p 3)) (fun _ => 0)
        (fun p => -Real.sin (p 0 - V * p 3)) (fun _ => 0)
      ∧ DivFree (fun _ => 0) (fun _ => 0) (fun p => Real.sin (p 0 - V * p 3))
      ∧ DivFree (fun _ => 0) (fun p => -Real.sin (p 0 - V * p 3)) (fun _ => 0) := by
  have hlin (p : Pt) : HasFDerivAt (fun q : Pt => q 0 - V * q 3)
      ((ContinuousLinearMap.proj 0 : Pt →L[ℝ] ℝ) -
        V • (ContinuousLinearMap.proj 3 : Pt →L[ℝ] ℝ)) p := by
    exact (hasFDerivAt_apply 0 p).sub ((hasFDerivAt_apply 3 p).const_mul V)
  have hsin (c : Fin 4) (p : Pt) :
      pd (fun q : Pt => Real.sin (q 0 - V * q 3)) c p =
        Real.cos (p 0 - V * p 3) *
          ((if c = 0 then 1 else 0) - V * (if c = 3 then 1 else 0)) := by
    have hs := (hlin p).sin
    simp only [pd, hs.fderiv, smul_apply, smul_eq_mul]
    congr 1
    simp [Pi.single_apply, eq_comm]
  constructor
  · intro p
    simp [pd_const, pd_neg, hsin]
    field_simp
  constructor
  · intro p
    simp [pd_const, hsin]
  · intro p
    simp [pd_const, pd_neg, hsin]

theorem eq909One : Eq909One := by
  intro V ψ hV
  constructor
  · intro v hmul heven
    rw [← heven] at hmul
    exact mul_self_eq_one_iff.mp hmul
  constructor
  · intro F
    funext i
    fin_cases i <;> simp [fieldT, beta]
  · intro hrel hcont hzero v hv
    have hsign (x : ℝ) (hx : |x| < V) : ψ x = 1 ∨ ψ x = -1 := by
      obtain ⟨hmul, heven⟩ := hrel x hx
      rw [← heven] at hmul
      exact mul_self_eq_one_iff.mp hmul
    by_contra hn
    have hvneg : ψ v = -1 := (hsign v hv).resolve_left hn
    have hvbounds : -V < v ∧ v < V := abs_lt.mp hv
    have hzero_ne (x : ℝ) (hx : |x| < V) : ψ x ≠ 0 := by
      rcases hsign x hx with hx' | hx' <;> simp [hx']
    by_cases hv0 : 0 ≤ v
    · have hc : ContinuousOn ψ (Set.Icc 0 v) := hcont.mono (by
        intro x hx
        exact ⟨lt_of_lt_of_le (by linarith : -V < 0) hx.1,
          lt_of_le_of_lt hx.2 hvbounds.2⟩)
      obtain ⟨x, hx, hψx⟩ :=
        (intermediate_value_Icc' hv0 hc (show (0 : ℝ) ∈ Set.Icc (ψ v) (ψ 0) by
          simp [hvneg, hzero]))
      have hxV : |x| < V := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hzero_ne x hxV) hψx
    · have hv0' : v ≤ 0 := le_of_lt (lt_of_not_ge hv0)
      have hc : ContinuousOn ψ (Set.Icc v 0) := hcont.mono (by
        intro x hx
        exact ⟨lt_of_lt_of_le hvbounds.1 hx.1,
          lt_of_le_of_lt hx.2 hV⟩)
      obtain ⟨x, hx, hψx⟩ :=
        (intermediate_value_Icc hv0' hc (show (0 : ℝ) ∈ Set.Icc (ψ v) (ψ 0) by
          simp [hvneg, hzero]))
      have hxV : |x| < V := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hzero_ne x hxV) hψx

/-! ## Unprinted -/

/-- "Äquivalent" (p. 908), the converse direction: six differentiable fields of k satisfying the Maxwell–Hertz
equations and both divergence equations in k give, by the rule of p. 908 at −v with ψ = 1, fields of K satisfying the
Maxwell–Hertz equations in K (`Eq908Primed` at −v; with `prime6_inverse` the fields of K are recovered from those of k
of `Eq909Final`). -/
theorem transformed_converse {V v : ℝ} (hv : |v| < V) (E : Pt → Fin 6 → ℝ)
    (hd : ∀ i, Differentiable ℝ (fun q => E q i)) (hM : MaxwellHertz6 V E) (hD : DivFree6 E) :
    MaxwellHertz6 V (prime6 1 V (-v) E) :=
  transformed_converse_of eq908Primed hv E hd hM hD

/-- p. 909, second display, as the print concludes it: if the footnote's symmetry holds for every v ≠ 0 with |v| < V,
Y′(−v) = −Y′(v) for the field (0, 0, 0, 0, 0, 1), then ψ(−v) = ψ(v) for every |v| < V. -/
theorem psi_even_of_symmetry {V : ℝ} (ψ : ℝ → ℝ)
    (hsym : ∀ v : ℝ, |v| < V → v ≠ 0 →
      fieldT (ψ (-v)) V (-v) ![0, 0, 0, 0, 0, 1] 1 = -(fieldT (ψ v) V v ![0, 0, 0, 0, 0, 1] 1)) :
    ∀ v : ℝ, |v| < V → ψ (-v) = ψ v := by
  intro v hv
  by_cases hv0 : v = 0
  · rw [hv0, neg_zero]
  · exact ((eq909Even V v 1 ψ hv hv0 one_ne_zero).2.2).mp (hsym v hv hv0)

end Einstein1905.Elektrodynamik
