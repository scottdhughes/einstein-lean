import EinsteinFormal.Nov1915.Proofs2
import EinsteinFormal.Nov1915.Statements3

/-!
# Proofs of (17)–(22a) of *Zur allgemeinen Relativitätstheorie* (4 November 1915)

Proves the statements of `EinsteinFormal.Nov1915.Statements3`.

The central fact is the compatibility of Γ with g^{μν}:
g^{μν}_c = Σ_ρ (Γ^μ_cρ g^{ρν} + Γ^ν_cρ g^{μρ}), which holds at every jet (`compatJ`; it is algebra once
g^{μν}_c is written as g^{μα} g^{νβ} times the derivative of g_αβ, `sandwich`). Differentiating it along a
curve of jets gives the first variation of 𝔏 (`hasDerivAt_LagJ`): (19) and (19a) are the case of a
straight line in the jet space, and the chain rule for ∂𝔏/∂x_σ in the first display of p. 784 is the case
of the jet of the field along the x_σ axis. The other displays use the compatibility at a point, the
product rule, and (for (22)) Schwarz's theorem for third derivatives.
-/

namespace Einstein1915.Nov4

open Filter Topology Finset

/-! ## Algebra at a point -/

/-- The algebra of (19), (19a): with E expressed through the compatibility relation, the derivative of
Σ G Γ Γ is −Σ (Σ Γ Γ) H + Σ Γ E. -/
theorem alg19 (G H : Fin 4 → Fin 4 → ℝ) (Γ γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hG : ∀ a b, G a b = G b a) (hH : ∀ a b, H a b = H b a)
    (hΓ : ∀ a b c, Γ a b c = Γ b a c) (hγ : ∀ a b c, γ a b c = γ b a c) :
    ∑ σ, ∑ τ, ∑ α, ∑ β, ((H σ τ * Γ σ β α + G σ τ * γ σ β α) * Γ τ α β
        + G σ τ * Γ σ β α * γ τ α β)
      = ∑ μ, ∑ ν, (-∑ α, ∑ β, Γ μ β α * Γ ν α β) * H μ ν
        + ∑ α, ∑ μ, ∑ ν, Γ μ ν α * ∑ ρ, (γ α ρ μ * G ρ ν + Γ α ρ μ * H ρ ν
            + γ α ρ ν * G μ ρ + Γ α ρ ν * H μ ρ) := by
  have g10 := hG 1 0; have g20 := hG 2 0; have g30 := hG 3 0
  have g21 := hG 2 1; have g31 := hG 3 1; have g32 := hG 3 2
  have h10 := hH 1 0; have h20 := hH 2 0; have h30 := hH 3 0
  have h21 := hH 2 1; have h31 := hH 3 1; have h32 := hH 3 2
  have c10 := hΓ 1 0; have c20 := hΓ 2 0; have c30 := hΓ 3 0
  have c21 := hΓ 2 1; have c31 := hΓ 3 1; have c32 := hΓ 3 2
  have d10 := hγ 1 0; have d20 := hγ 2 0; have d30 := hγ 3 0
  have d21 := hγ 2 1; have d31 := hγ 3 1; have d32 := hγ 3 2
  simp only [Fin.sum_univ_four, Fin.isValue, g10, g20, g30, g21, g31, g32, h10, h20, h30, h21, h31,
    h32, c10, c20, c30, c21, c31, c32, d10, d20, d30, d21, d31, d32]
  ring

/-- g^{μα} g^{νρ} (Σ_st X_st g_sρ g_tα) = X_νμ: the contraction of g^{μν} with g_μν twice. -/
theorem sandwich (G : Matrix (Fin 4) (Fin 4) ℝ) (hdet : G.det ≠ 0) (hG : ∀ a b, G a b = G b a)
    (X : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ ρ, ∑ α, G μ α * G ν ρ * (∑ s, ∑ t, X s t * G⁻¹ s ρ * G⁻¹ t α) = X ν μ := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  have hLT : Matrix.transpose G⁻¹ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext a b
    exact hG b a
  have h1 : ∀ ρ α, ∑ s, ∑ t, X s t * G⁻¹ s ρ * G⁻¹ t α = (Matrix.transpose G⁻¹ * Matrix.of X * G⁻¹) ρ α := by
    intro ρ α
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∀ Y : Matrix (Fin 4) (Fin 4) ℝ,
      ∑ ρ, ∑ α, G μ α * G ν ρ * Y ρ α = (G * Y * G) ν μ := by
    intro Y
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ => by rw [hG μ α]; ring
  have hm : G * (G⁻¹ * Matrix.of X * G⁻¹) * G = Matrix.of X := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  simp only [h1]
  rw [h2, hLT, hm, Matrix.of_apply]

/-! ## Determinant and inverse of a family of matrices -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : E}

theorem det_eq_sum (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det = ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i :=
  Matrix.det_apply' A

theorem differentiableAt_det' {M : E → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) t) :
    DifferentiableAt ℝ (fun y => (M y).det) t := by
  simp only [det_eq_sum]
  exact DifferentiableAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd fun i _ => (hM (σ i) i).hasFDerivAt).differentiableAt.const_mul _

theorem differentiableAt_inv' {M : E → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) t) (hdet : (M t).det ≠ 0) (a b : Fin 4) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) t := by
  simp_rw [inv_apply_eq, Matrix.adjugate_apply]
  refine ((differentiableAt_det' hM).fun_inv hdet).fun_mul (differentiableAt_det' fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hM i j

theorem contDiffAt_det {n : WithTop ℕ∞} {M : E → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) t) :
    ContDiffAt ℝ n (fun y => (M y).det) t := by
  simp only [det_eq_sum]
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hM (σ i) i)

theorem contDiffAt_inv {n : WithTop ℕ∞} {M : E → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) t) (hdet : (M t).det ≠ 0) (a b : Fin 4) :
    ContDiffAt ℝ n (fun y => (M y)⁻¹ a b) t := by
  simp_rw [inv_apply_eq, Matrix.adjugate_apply]
  refine ((contDiffAt_det hM).fun_inv hdet).mul (contDiffAt_det fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hM i j

end General

theorem contDiffAt_pd {m n : WithTop ℕ∞} {f : Pt → ℝ} {x : Pt} (hf : ContDiffAt ℝ n f x)
    (hmn : m + 1 ≤ n) (c : Fin 4) : ContDiffAt ℝ m (pd f c) x :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

/-- ∂f/∂x_c is the derivative of f along the x_c axis. -/
theorem hasDerivAt_line {f : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x) (c : Fin 4) :
    HasDerivAt (fun s : ℝ => f (x + s • Pi.single c 1)) (pd f c x) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • (Pi.single c 1 : Pt)) (Pi.single c 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c (1 : ℝ) : Pt)).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

/-! ## The jet: symmetry and the compatibility of Γ with g^{μν} -/

section Jet

variable (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)

theorem dlow_symm (hD : ∀ c a b, D c a b = D c b a) (c m n : Fin 4) :
    dlow G D c m n = dlow G D c n m := by
  simp only [dlow, neg_inj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by rw [hD c u s]; ring

theorem brJ_symm (hD : ∀ c a b, D c a b = D c b a) (μ ν α : Fin 4) :
    brJ G D μ ν α = brJ G D ν μ α := by
  simp only [brJ, dlow_symm G D hD α μ ν]
  ring

theorem ΓJ_symm (hD : ∀ c a b, D c a b = D c b a) (μ ν σ : Fin 4) :
    ΓJ G D μ ν σ = ΓJ G D ν μ σ := by
  simp only [ΓJ, brJ_symm G D hD μ ν]

theorem brJ_add (hD : ∀ c a b, D c a b = D c b a) (c p q : Fin 4) :
    brJ G D c p q + brJ G D c q p = dlow G D c p q := by
  simp only [brJ, dlow_symm G D hD c q p]
  ring

/-- Compatibility at a jet: g^{μν}_c = Σ_ρ (Γ^μ_cρ g^{ρν} + Γ^ν_cρ g^{μρ}). -/
theorem compatJ (hdet : G.det ≠ 0) (hG : ∀ a b, G a b = G b a) (hD : ∀ c a b, D c a b = D c b a)
    (c μ ν : Fin 4) :
    D c μ ν = ∑ ρ, (ΓJ G D c ρ μ * G ρ ν + ΓJ G D c ρ ν * G μ ρ) := by
  have e1 : ∑ ρ, (ΓJ G D c ρ μ * G ρ ν + ΓJ G D c ρ ν * G μ ρ)
      = ∑ ρ, (ΓJ G D c ρ μ * G ν ρ + ΓJ G D c ρ ν * G μ ρ) :=
    Finset.sum_congr rfl fun ρ _ => by rw [hG ρ ν]
  have e2 : ∑ ρ, (ΓJ G D c ρ μ * G ν ρ + ΓJ G D c ρ ν * G μ ρ)
      = -∑ ρ, ∑ α, G μ α * G ν ρ * (brJ G D c ρ α + brJ G D c α ρ) := by
    simp only [ΓJ, Fin.sum_univ_four]
    ring
  rw [e1, e2]
  simp only [brJ_add G D hD, dlow, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [sandwich G hdet hG (D c) μ ν, hD c ν μ]

end Jet

/-! ## The first variation of 𝔏 along a curve of jets -/

theorem differentiableAt_ΓJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : E}
    {G : E → Matrix (Fin 4) (Fin 4) ℝ} {D : E → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hG : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) t)
    (hGi : ∀ a b, DifferentiableAt ℝ (fun y => (G y)⁻¹ a b) t)
    (hD : ∀ c a b, DifferentiableAt ℝ (fun y => D y c a b) t) (μ ν σ : Fin 4) :
    DifferentiableAt ℝ (fun y => ΓJ (G y) (D y) μ ν σ) t := by
  have hdl : ∀ c m n, DifferentiableAt ℝ (fun y => dlow (G y) (D y) c m n) t := fun c m n =>
    (DifferentiableAt.fun_sum fun s _ => DifferentiableAt.fun_sum fun u _ =>
      ((hD c s u).fun_mul (hGi s m)).fun_mul (hGi u n)).fun_neg
  have hbr : ∀ m n a, DifferentiableAt ℝ (fun y => brJ (G y) (D y) m n a) t := fun m n a =>
    (((hdl n m a).fun_add (hdl m n a)).fun_sub (hdl a m n)).const_mul _
  exact (DifferentiableAt.fun_sum fun α _ => (hG σ α).fun_mul (hbr μ ν α)).fun_neg

/-- Along a curve of symmetric jets (g^{μν}(t), g^{μν}_c(t)) with derivatives (H, E) at 0,
d𝔏/dt = Σ_μν (−Σ_αβ Γ^α_μβ Γ^β_να) H_μν + Σ_αμν Γ^α_μν E_αμν. -/
theorem hasDerivAt_LagJ {G : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {D : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : Matrix (Fin 4) (Fin 4) ℝ} {E : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hG : ∀ a b, HasDerivAt (fun t => G t a b) (H a b) 0)
    (hD : ∀ c a b, HasDerivAt (fun t => D t c a b) (E c a b) 0)
    (hdet : (G 0).det ≠ 0)
    (hGs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, G t a b = G t b a)
    (hDs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c a b, D t c a b = D t c b a) :
    HasDerivAt (fun t => LagJ (G t) (D t))
      (∑ μ, ∑ ν, (-∑ α, ∑ β, ΓJ (G 0) (D 0) μ β α * ΓJ (G 0) (D 0) ν α β) * H μ ν
        + ∑ α, ∑ μ, ∑ ν, ΓJ (G 0) (D 0) μ ν α * E α μ ν) 0 := by
  have hGd : ∀ a b, DifferentiableAt ℝ (fun t => G t a b) 0 := fun a b => (hG a b).differentiableAt
  have hDd : ∀ c a b, DifferentiableAt ℝ (fun t => D t c a b) 0 :=
    fun c a b => (hD c a b).differentiableAt
  have hΓd := differentiableAt_ΓJ hGd (differentiableAt_inv' hGd hdet) hDd
  have hdet_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (G t).det ≠ 0 :=
    (differentiableAt_det' hGd).continuousAt.eventually_ne hdet
  set γ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun μ ν σ => deriv (fun t => ΓJ (G t) (D t) μ ν σ) 0
  have hγ : ∀ μ ν σ, HasDerivAt (fun t => ΓJ (G t) (D t) μ ν σ) (γ μ ν σ) 0 :=
    fun μ ν σ => (hΓd μ ν σ).hasDerivAt
  have hG0 : ∀ a b, G 0 a b = G 0 b a := hGs.self_of_nhds
  have hD0 : ∀ c a b, D 0 c a b = D 0 c b a := hDs.self_of_nhds
  have hH : ∀ a b, H a b = H b a := fun a b =>
    (hG a b).unique ((hG b a).congr_of_eventuallyEq (hGs.mono fun t ht => ht a b))
  have hγs : ∀ a b c, γ a b c = γ b a c := fun a b c =>
    (hγ a b c).unique ((hγ b a c).congr_of_eventuallyEq
      (hDs.mono fun t ht => ΓJ_symm (G t) (D t) ht a b c))
  have hstar : ∀ c μ ν, E c μ ν = ∑ ρ, (γ c ρ μ * G 0 ρ ν + ΓJ (G 0) (D 0) c ρ μ * H ρ ν
      + γ c ρ ν * G 0 μ ρ + ΓJ (G 0) (D 0) c ρ ν * H μ ρ) := by
    intro c μ ν
    have hR : HasDerivAt
        (fun t => ∑ ρ, (ΓJ (G t) (D t) c ρ μ * G t ρ ν + ΓJ (G t) (D t) c ρ ν * G t μ ρ))
        (∑ ρ, ((γ c ρ μ * G 0 ρ ν + ΓJ (G 0) (D 0) c ρ μ * H ρ ν)
          + (γ c ρ ν * G 0 μ ρ + ΓJ (G 0) (D 0) c ρ ν * H μ ρ))) 0 :=
      HasDerivAt.fun_sum fun ρ _ => ((hγ c ρ μ).fun_mul (hG ρ ν)).fun_add ((hγ c ρ ν).fun_mul (hG μ ρ))
    have hL : HasDerivAt (fun t => D t c μ ν) _ 0 := hR.congr_of_eventuallyEq
      ((hdet_ev.and (hGs.and hDs)).mono fun t h => compatJ (G t) (D t) h.1 h.2.1 h.2.2 c μ ν)
    rw [(hD c μ ν).unique hL]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hLag : HasDerivAt (fun t => LagJ (G t) (D t))
      (∑ σ, ∑ τ, ∑ α, ∑ β, ((H σ τ * ΓJ (G 0) (D 0) σ β α + G 0 σ τ * γ σ β α)
        * ΓJ (G 0) (D 0) τ α β + G 0 σ τ * ΓJ (G 0) (D 0) σ β α * γ τ α β)) 0 :=
    HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun τ _ => HasDerivAt.fun_sum fun α _ =>
      HasDerivAt.fun_sum fun β _ => ((hG σ τ).fun_mul (hγ σ β α)).fun_mul (hγ τ α β)
  refine hLag.congr_deriv ?_
  simp only [hstar]
  exact alg19 (G 0) H (ΓJ (G 0) (D 0)) γ hG0 hH (ΓJ_symm (G 0) (D 0) hD0) hγs

/-! ## (19), (19a) -/

theorem eq19 : Eq19 := by
  intro G D hdet hG hD H E hH hE
  refine ⟨?_, fun μ ν => ?_, fun α μ ν => ΓJ_symm G D hD μ ν α⟩
  · have hc : ∀ a b, HasDerivAt (fun t : ℝ => (G + t • H) a b) (H a b) 0 := fun a b => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H a b)).const_add (G a b)
    have hd : ∀ c a b, HasDerivAt (fun t : ℝ => D c a b + t * E c a b) (E c a b) 0 := fun c a b => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (E c a b)).const_add (D c a b)
    have h := hasDerivAt_LagJ (G := fun t => G + t • H) (D := fun t c a b => D c a b + t * E c a b)
      hc hd (by simpa using hdet)
      (Filter.Eventually.of_forall fun t a b => by simp [hG a b, hH a b])
      (Filter.Eventually.of_forall fun t c a b => by simp [hD c a b, hE c a b])
    simpa using h
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _

/-! ## More algebra at a point -/

theorem canon {β : Type*} (f : Fin 4 → Fin 4 → β) (h : ∀ a b, f a b = f b a) :
    f 1 0 = f 0 1 ∧ f 2 0 = f 0 2 ∧ f 3 0 = f 0 3 ∧ f 2 1 = f 1 2 ∧ f 3 1 = f 1 3 ∧ f 3 2 = f 2 3 :=
  ⟨h 1 0, h 2 0, h 3 0, h 2 1, h 3 1, h 3 2⟩

/-- Σ_μν g^{μν}_σ Γ^λ_μν = 2 Σ g^{μν} Γ^α_μσ Γ^λ_να, with g^{μν}_σ by the compatibility relation. -/
theorem alg_trace (G : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hG : ∀ a b, G a b = G b a) (hΓ : ∀ a b, Γ a b = Γ b a) (σ l : Fin 4) :
    ∑ μ, ∑ ν, (∑ ρ, (Γ σ ρ μ * G ρ ν + Γ σ ρ ν * G μ ρ)) * Γ μ ν l
      = 2 * ∑ μ, ∑ ν, ∑ α, G μ ν * Γ μ σ α * Γ ν α l := by
  obtain ⟨g10, g20, g30, g21, g31, g32⟩ := canon G hG
  obtain ⟨c10, c20, c30, c21, c31, c32⟩ := canon Γ hΓ
  fin_cases σ <;> fin_cases l <;>
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, g10, g20, g30,
      g21, g31, g32, c10, c20, c30, c21, c31, c32] <;> ring

/-- Σ_ανμ Γ^α_μν g^{μν}_α = 2 𝔏, with g^{μν}_α by the compatibility relation. -/
theorem alg_lag (G : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hG : ∀ a b, G a b = G b a) (hΓ : ∀ a b, Γ a b = Γ b a) :
    ∑ α, ∑ μ, ∑ ν, Γ μ ν α * ∑ ρ, (Γ α ρ μ * G ρ ν + Γ α ρ ν * G μ ρ)
      = 2 * ∑ σ, ∑ τ, ∑ α, ∑ β, G σ τ * Γ σ β α * Γ τ α β := by
  obtain ⟨g10, g20, g30, g21, g31, g32⟩ := canon G hG
  obtain ⟨c10, c20, c30, c21, c31, c32⟩ := canon Γ hΓ
  simp only [Fin.sum_univ_four, Fin.isValue, g10, g20, g30, g21, g31, g32, c10, c20, c30, c21, c31,
    c32]
  ring

/-- The algebra of the first display of p. 785. -/
theorem alg785 (G : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hG : ∀ a b, G a b = G b a) (hΓ : ∀ a b, Γ a b = Γ b a) (l μ : Fin 4) :
    ∑ ν, ∑ α, Γ μ ν α * ∑ ρ, (Γ α ρ ν * G ρ l + Γ α ρ l * G ν ρ)
      = ∑ ν, ∑ α, ∑ β, G ν l * Γ μ β α * Γ ν α β
        + ∑ α, ∑ β, ∑ ν, G ν β * Γ ν μ α * Γ β α l := by
  obtain ⟨g10, g20, g30, g21, g31, g32⟩ := canon G hG
  obtain ⟨c10, c20, c30, c21, c31, c32⟩ := canon Γ hΓ
  fin_cases l <;> fin_cases μ <;>
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, g10, g20, g30,
      g21, g31, g32, c10, c20, c30, c21, c31, c32] <;> ring

/-- The algebra of the second display of p. 784 (`P` is ∂g_μν/∂x_σ). -/
theorem alg784b (G P T : Fin 4 → Fin 4 → ℝ) (hG : ∀ a b, G a b = G b a) (hP : ∀ a b, P a b = P b a) :
    1 / 2 * ∑ μ, ∑ τ, ∑ ν, G τ μ * P μ ν * ∑ ρ, G ρ ν * T τ ρ
      = -(1 / 2) * ∑ μ, ∑ ν, (-∑ p, ∑ q, G μ p * P p q * G q ν) * T μ ν := by
  obtain ⟨g10, g20, g30, g21, g31, g32⟩ := canon G hG
  obtain ⟨p10, p20, p30, p21, p31, p32⟩ := canon P hP
  simp only [Fin.sum_univ_four, Fin.isValue, g10, g20, g30, g21, g31, g32, p10, p20, p30, p21, p31, p32]
  ring

/-! ## The jet of a field -/

section Field

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}

theorem det_inv_ne {A : Matrix (Fin 4) (Fin 4) ℝ} (h : A.det ≠ 0) : (A⁻¹).det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero h

theorem gd_symm (hU : IsOpen U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) {y : Pt} (hy : y ∈ U)
    (c μ ν : Fin 4) : gd g c y μ ν = gd g c y ν μ :=
  pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hy] with z hz using inv_symm (hs z hz) μ ν) c

variable (hU : IsOpen U) (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
  (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0)
include hU hC1 hs hdet

theorem dlow_jet {y : Pt} (hy : y ∈ U) (c m n : Fin 4) :
    dlow (g y)⁻¹ (fun c => gd g c y) c m n = pd (fun z => g z m n) c y := by
  have hG : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y :=
    fun i j => ((hC1 i j).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hI : ∀ i j, DifferentiableAt ℝ (fun z => (g z)⁻¹ i j) y := differentiableAt_inv hG (hdet y hy)
  have hii : ∀ z ∈ U, ((g z)⁻¹)⁻¹ = g z := fun z hz =>
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet z hz))
  have hpd : pd (fun z => g z m n) c y = pd (fun z => ((g z)⁻¹)⁻¹ m n) c y :=
    pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hy] with z hz using by rw [hii z hz]) c
  have h := pd_inv (M := fun z => (g z)⁻¹) hU hy hI (fun z hz => det_inv_ne (hdet z hz)) m n c
  simp only [hii y hy] at h
  rw [hpd, h]
  simp only [dlow, gd, hii y hy, neg_inj]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hs y hy p m]; ring

theorem ΓJ_jet {y : Pt} (hy : y ∈ U) (μ ν σ : Fin 4) :
    ΓJ (g y)⁻¹ (fun c => gd g c y) μ ν σ = Γ g μ ν σ y := by
  simp only [ΓJ, Γ, chr, brJ, br, dlow_jet hU hC1 hs hdet hy]

theorem Lag_jet {y : Pt} (hy : y ∈ U) :
    Lag g y = ∑ σ, ∑ τ, ∑ α, ∑ β, (g y)⁻¹ σ τ * Γ g σ β α y * Γ g τ α β y := by
  simp only [Lag, LagJ, ΓJ_jet hU hC1 hs hdet hy]

/-- Compatibility along the field: g^{μν}_c = Σ_ρ (Γ^μ_cρ g^{ρν} + Γ^ν_cρ g^{μρ}). -/
theorem compat_field {y : Pt} (hy : y ∈ U) (c μ ν : Fin 4) :
    gd g c y μ ν = ∑ ρ, (Γ g c ρ μ y * (g y)⁻¹ ρ ν + Γ g c ρ ν y * (g y)⁻¹ μ ρ) := by
  have h := compatJ (g y)⁻¹ (fun c => gd g c y) (det_inv_ne (hdet y hy)) (inv_symm (hs y hy))
    (fun c a b => gd_symm hU hs hy c a b) c μ ν
  simpa only [ΓJ_jet hU hC1 hs hdet hy] using h

theorem Γ_symm {y : Pt} (hy : y ∈ U) (μ ν σ : Fin 4) : Γ g μ ν σ y = Γ g ν μ σ y := by
  rw [← ΓJ_jet hU hC1 hs hdet hy, ← ΓJ_jet hU hC1 hs hdet hy]
  exact ΓJ_symm _ _ (fun c a b => gd_symm hU hs hy c a b) μ ν σ

omit hC1 hdet in
theorem gd_symm' {y : Pt} (hy : y ∈ U) (c μ ν : Fin 4) : gd g c y μ ν = gd g c y ν μ :=
  gd_symm hU hs hy c μ ν

/-- Σ_μν g^{μν}_σ Γ^λ_μν = 2 Σ g^{μν} Γ^α_μσ Γ^λ_να. -/
theorem trace_field {y : Pt} (hy : y ∈ U) (σ l : Fin 4) :
    ∑ μ, ∑ ν, gd g σ y μ ν * Γ g μ ν l y
      = 2 * ∑ μ, ∑ ν, ∑ α, (g y)⁻¹ μ ν * Γ g μ σ α y * Γ g ν α l y := by
  simp only [compat_field hU hC1 hs hdet hy]
  exact alg_trace (fun a b => (g y)⁻¹ a b) (fun a b c => Γ g a b c y) (inv_symm (hs y hy))
    (fun a b => funext fun c => Γ_symm hU hC1 hs hdet hy a b c) σ l

end Field

/-! ## (18) with (19), (19a) gives (16a) -/

theorem sq_sum_zero2 {f : Fin 4 → Fin 4 → ℝ} (h : ∑ a, ∑ b, f a b * f a b = 0) (a b : Fin 4) :
    f a b = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => mul_self_nonneg (f a b)).mp h a (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (f a b)).mp h1 b
    (Finset.mem_univ b)
  exact mul_self_eq_zero.mp h2

theorem sq_sum_zero3 {f : Fin 4 → Fin 4 → Fin 4 → ℝ} (h : ∑ a, ∑ b, ∑ c, f a b c * f a b c = 0)
    (a b c : Fin 4) : f a b c = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => mul_self_nonneg (f a b c)).mp h a (Finset.mem_univ a)
  exact sq_sum_zero2 h1 b c

theorem eq18_16a : Eq18_16a := by
  intro U g hU hC2 hs hdet A B hA hB hvar x hx μ ν
  have hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U := fun μ ν => (hC2 μ ν).of_le (by norm_num)
  -- at each point of U the coefficients are those of (19), (19a)
  have hcoef : ∀ y ∈ U, (∀ a b, A a b y = -∑ α, ∑ β, Γ g a β α y * Γ g b α β y)
      ∧ ∀ c a b, B c a b y = Γ g a b c y := by
    intro y hy
    set G := (g y)⁻¹
    set Dj : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c => gd g c y
    have h19 := eq19 G Dj (det_inv_ne (hdet y hy)) (inv_symm (hs y hy)) (fun c a b => gd_symm hU hs hy c a b)
    have huniq : ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ a b, H a b = H b a) → (∀ c a b, E c a b = E c b a) →
        ∑ a, ∑ b, A a b y * H a b + ∑ c, ∑ a, ∑ b, B c a b y * E c a b
          = ∑ a, ∑ b, (-∑ α, ∑ β, ΓJ G Dj a β α * ΓJ G Dj b α β) * H a b
            + ∑ c, ∑ a, ∑ b, ΓJ G Dj a b c * E c a b := fun H E hH hE =>
      (hvar y hy H E hH hE).unique (h19 H E hH hE).1
    have hJ : ∀ a b c, ΓJ G Dj a b c = Γ g a b c y := ΓJ_jet hU hC1 hs hdet hy
    refine ⟨fun a b => ?_, fun c a b => ?_⟩
    · set H0 : Matrix (Fin 4) (Fin 4) ℝ :=
        Matrix.of fun a b => A a b y - -∑ α, ∑ β, ΓJ G Dj a β α * ΓJ G Dj b α β
      have hH0 : ∀ a b, H0 a b = H0 b a := fun a b => by
        simp only [H0, Matrix.of_apply, hA y hy a b, (h19 0 0 (fun _ _ => rfl) (fun _ _ _ => rfl)).2.1 a b]
      have h := huniq H0 0 hH0 (fun _ _ _ => rfl)
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
      have e : ∀ a b, H0 a b * H0 a b
          = A a b y * H0 a b - (-∑ α, ∑ β, ΓJ G Dj a β α * ΓJ G Dj b α β) * H0 a b := fun a b => by
        rw [← sub_mul]; rfl
      have hz : ∑ a, ∑ b, H0 a b * H0 a b = 0 := by
        simp only [e, Finset.sum_sub_distrib, h, sub_self]
      have := sq_sum_zero2 hz a b
      simp only [H0, Matrix.of_apply, sub_eq_zero, hJ] at this
      exact this
    · set E0 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a b => B c a b y - ΓJ G Dj a b c
      have hE0 : ∀ c a b, E0 c a b = E0 c b a := fun c a b => by
        simp only [E0, hB y hy c a b, ΓJ_symm G Dj (fun c a b => gd_symm hU hs hy c a b) a b c]
      have h := huniq 0 E0 (fun _ _ => rfl) hE0
      simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h
      have hz : ∑ c, ∑ a, ∑ b, E0 c a b * E0 c a b = 0 := by
        simp only [E0, sub_mul, Finset.sum_sub_distrib, h, sub_self]
      have := sq_sum_zero3 hz c a b
      simp only [E0, sub_eq_zero, hJ] at this
      exact this
  have hB' : ∀ α, pd (B α μ ν) α x = pd (Γ g μ ν α) α x := fun α =>
    pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hx] with y hy using (hcoef y hy).2 α μ ν) α
  have hval : ∑ α, pd (B α μ ν) α x - A μ ν x = L16a g μ ν x := by
    simp only [hB', (hcoef x hx).1 μ ν, L16a, sub_neg_eq_add]
  exact ⟨hval, fun κ T => by rw [hval]⟩

/-! ## The second display of p. 784, (20b) and the second display of p. 785 -/

theorem eq784b : Eq784b := by
  intro U g hU hC1 hs hdet T x hx σ
  have hG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => ((hC1 i j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have key : 1 / 2 * ∑ μ, ∑ τ, ∑ ν, (g x)⁻¹ τ μ * pd (fun y => g y μ ν) σ x * Tmix g T ν τ x
      = -(1 / 2) * ∑ μ, ∑ ν, gd g σ x μ ν * T μ ν x := by
    simp only [Tmix, gd, pd_inv (M := g) hU hx hG hdet]
    exact alg784b (fun a b => (g x)⁻¹ a b) (fun a b => pd (fun y => g y a b) σ x) (fun a b => T a b x)
      (inv_symm (hs x hx)) (fun a b => pd_symm hU hs hx a b σ)
  rw [key]

theorem eq20b : Eq20b := by
  intro U g hU hC1 hs hdet κ hκ x hx l σ
  have key : κ * t20a g κ l σ x = rhs20b g l σ x := by
    simp only [t20a, rhs20b, Lag_jet hU hC1 hs hdet hx, trace_field hU hC1 hs hdet hx σ l]
    field_simp
  refine ⟨key, ?_⟩
  rw [← key]
  constructor
  · intro h
    have h1 : (κ - 1) * t20a g κ l σ x = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left; linarith
    · right; rw [h2, mul_zero]
  · rintro (h1 | h1)
    · rw [h1, one_mul]
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hκ
      · rw [h2, mul_zero]

theorem eq785b : Eq785b := by
  intro U g hU hC1 hs hdet κ T hκ x hx l μ
  have key := (eq20b U g hU hC1 hs hdet κ hκ x hx l μ).1
  have hS : ∑ α, ∑ β, ∑ ν, (g x)⁻¹ ν β * Γ g ν μ α x * Γ g β α l x
      = ∑ ρ, ∑ ν, ∑ α, (g x)⁻¹ ρ ν * Γ g ρ μ α x * Γ g ν α l x := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hS]
  unfold rhs20b at key
  constructor
  · intro h
    linear_combination h + key
  · intro h
    linear_combination h - key

/-! ## The remark after (21a) -/

theorem eq21a_det : Eq21a_det := by
  intro U g hU hdet1 κ T hκ x hx h21a
  have hlog : ∀ y ∈ U, ∀ β, pd (fun z => Real.log (Real.sqrt (-(g z).det))) β y = 0 := by
    intro y hy β
    rw [pd_eq_of_eventuallyEq (h := fun _ => (0 : ℝ)) (by
      filter_upwards [hU.mem_nhds hy] with z hz
      rw [hdet1 z hz]
      simp) β, pd_const]
  have h0 : lhs21a g x = 0 := by
    unfold lhs21a
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rw [pd_eq_of_eventuallyEq (h := fun _ => (0 : ℝ)) (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hlog y hy β, mul_zero]) α, pd_const]
  rw [h0] at h21a
  rcases mul_eq_zero.mp h21a.symm with h | h
  · exact absurd (neg_eq_zero.mp h) hκ
  · exact h

/-! ## Calculus along a C² field -/

/-- The contraction Σ_μν g^{μν} Γ^α_μν, as algebra in g^{μν} and ∂g_μν/∂x_c (`dg m n c`). -/
theorem alg_contract (G : Fin 4 → Fin 4 → ℝ) (dg : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hG : ∀ a b, G a b = G b a) (hdg : ∀ a b c, dg a b c = dg b a c) (α : Fin 4) :
    ∑ μ, ∑ ν, G μ ν * -∑ ρ, G α ρ * (1 / 2 * (dg μ ρ ν + dg ν ρ μ - dg μ ν ρ))
      = ∑ β, -∑ p, ∑ q, G α p * dg p q β * G q β
        + ∑ β, G α β * (1 / 2 * ∑ a, ∑ s, G s a * dg s a β) := by
  fin_cases α <;> simp only [Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    hG, hdg] <;> ring

theorem pd_sum2 {x : Pt} {F : Fin 4 → Fin 4 → Pt → ℝ} (hF : ∀ i j, DifferentiableAt ℝ (F i j) x)
    (c : Fin 4) : pd (fun y => ∑ i, ∑ j, F i j y) c x = ∑ i, ∑ j, pd (F i j) c x := by
  rw [pd_sum (F := fun i y => ∑ j, F i j y) (fun i => DifferentiableAt.fun_sum fun j _ => hF i j)]
  exact Finset.sum_congr rfl fun i _ => pd_sum (hF i) c

section Field2

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
  (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
  (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0)
include hU hC2

theorem C1_of_C2 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U := fun μ ν => (hC2 μ ν).of_le (by norm_num)

theorem C2at {y : Pt} (hy : y ∈ U) (i j : Fin 4) : ContDiffAt ℝ 2 (fun z => g z i j) y :=
  (hC2 i j).contDiffAt (hU.mem_nhds hy)

include hdet

theorem inv_C2 {y : Pt} (hy : y ∈ U) (a b : Fin 4) : ContDiffAt ℝ 2 (fun z => (g z)⁻¹ a b) y :=
  contDiffAt_inv (C2at hU hC2 hy) (hdet y hy) a b

theorem inv_d {y : Pt} (hy : y ∈ U) (a b : Fin 4) : DifferentiableAt ℝ (fun z => (g z)⁻¹ a b) y :=
  (inv_C2 hU hC2 hdet hy a b).differentiableAt two_ne_zero

theorem Γ_d {y : Pt} (hy : y ∈ U) (μ ν σ : Fin 4) : DifferentiableAt ℝ (Γ g μ ν σ) y := by
  show DifferentiableAt ℝ (fun x => -∑ α, (g x)⁻¹ σ α * br g μ ν α x) y
  exact (DifferentiableAt.fun_sum fun α _ => (inv_d hU hC2 hdet hy σ α).fun_mul
    (differentiableAt_br (C2at hU hC2 hy) μ ν α)).fun_neg

theorem gd_d {y : Pt} (hy : y ∈ U) (c μ ν : Fin 4) : DifferentiableAt ℝ (fun z => gd g c z μ ν) y :=
  differentiableAt_pd (inv_C2 hU hC2 hdet hy μ ν) c

include hs

theorem Lag_d {y : Pt} (hy : y ∈ U) : DifferentiableAt ℝ (Lag g) y := by
  have hev : Lag g =ᶠ[𝓝 y]
      fun z => ∑ σ, ∑ τ, ∑ α, ∑ β, (g z)⁻¹ σ τ * Γ g σ β α z * Γ g τ α β z := by
    filter_upwards [hU.mem_nhds hy] with z hz using Lag_jet hU (C1_of_C2 hU hC2) hs hdet hz
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun τ _ =>
    DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((inv_d hU hC2 hdet hy σ τ).fun_mul (Γ_d hU hC2 hdet hy σ β α)).fun_mul (Γ_d hU hC2 hdet hy τ α β)

/-- The chain rule for 𝔏 along the field, with (19), (19a):
∂𝔏/∂x_σ = Σ_μν (−Σ_αβ Γ^α_μβ Γ^β_να) g^{μν}_σ + Σ_αμν Γ^α_μν ∂g^{μν}_α/∂x_σ. -/
theorem pd_Lag {x : Pt} (hx : x ∈ U) (σ : Fin 4) :
    pd (Lag g) σ x
      = ∑ μ, ∑ ν, (-∑ α, ∑ β, Γ g μ β α x * Γ g ν α β x) * gd g σ x μ ν
        + ∑ α, ∑ μ, ∑ ν, Γ g μ ν α x * pd (fun z => gd g α z μ ν) σ x := by
  set e : Pt := Pi.single σ 1
  have hline : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • e ∈ U := by
    have hc : Continuous (fun t : ℝ => x + t • e) := continuous_const.add (continuous_id.smul continuous_const)
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  have h := hasDerivAt_LagJ (G := fun t => (g (x + t • e))⁻¹) (D := fun t c a b => gd g c (x + t • e) a b)
    (H := Matrix.of fun a b => gd g σ x a b) (E := fun c a b => pd (fun z => gd g c z a b) σ x)
    (fun a b => hasDerivAt_line (inv_d hU hC2 hdet hx a b) σ)
    (fun c a b => hasDerivAt_line (gd_d hU hC2 hdet hx c a b) σ)
    (by simpa using det_inv_ne (hdet x hx))
    (hline.mono fun t ht a b => inv_symm (hs _ ht) a b)
    (hline.mono fun t ht c a b => gd_symm hU hs ht c a b)
  simp only [zero_smul, add_zero, Matrix.of_apply, ΓJ_jet hU (C1_of_C2 hU hC2) hs hdet hx] at h
  exact (hasDerivAt_line (Lag_d hU hC2 hs hdet hx) σ).unique h

/-- The first display of p. 784, as an identity. -/
theorem eq784a_id {x : Pt} (hx : x ∈ U) (σ : Fin 4) :
    ∑ α, ∑ μ, ∑ ν, pd (fun y => gd g σ y μ ν * Γ g μ ν α y) α x - pd (Lag g) σ x
      = ∑ μ, ∑ ν, gd g σ x μ ν * L16a g μ ν x := by
  have hpm : ∀ α μ ν, pd (fun y => gd g σ y μ ν * Γ g μ ν α y) α x
      = gd g σ x μ ν * pd (Γ g μ ν α) α x + Γ g μ ν α x * pd (fun z => gd g α z μ ν) σ x := by
    intro α μ ν
    rw [pd_mul (gd_d hU hC2 hdet hx σ μ ν) (Γ_d hU hC2 hdet hx μ ν α)]
    congr 1
    exact congrArg (Γ g μ ν α x * ·) (pd2_comm (inv_C2 hU hC2 hdet hx μ ν) σ α)
  rw [pd_Lag hU hC2 hs hdet hx σ]
  simp only [hpm, L16a, Fin.sum_univ_four]
  ring

end Field2

theorem eq784a : Eq784a := fun _ _ hU hC2 hs hdet _ hx σ => eq784a_id hU hC2 hs hdet hx σ

/-! ## (20) -/

theorem eq20 : Eq20 := by
  intro U g hU hC2 hs hdet κ T hκ x hx hT hfe σ
  have hTm : ∀ l, DifferentiableAt ℝ (Tmix g T l σ) x := fun l =>
    DifferentiableAt.fun_sum fun ν _ => (inv_d hU hC2 hdet hx ν l).fun_mul (hT σ ν)
  have hS : ∀ l, DifferentiableAt ℝ (fun y => ∑ μ, ∑ ν, gd g σ y μ ν * Γ g μ ν l y) x := fun l =>
    DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      (gd_d hU hC2 hdet hx σ μ ν).fun_mul (Γ_d hU hC2 hdet hx μ ν l)
  have hLd := Lag_d hU hC2 hs hdet hx
  have hL1 : ∀ l, DifferentiableAt ℝ (fun y => Lag g y * (if l = σ then (1 : ℝ) else 0)) x := fun l =>
    hLd.fun_mul (differentiableAt_const _)
  have ht : ∀ l, DifferentiableAt ℝ (t20a g κ l σ) x := fun l => ((hL1 l).fun_sub (hS l)).const_mul _
  have hpt : ∀ l, pd (t20a g κ l σ) l x = 1 / (2 * κ) * (pd (Lag g) l x * (if l = σ then 1 else 0)
      - ∑ μ, ∑ ν, pd (fun y => gd g σ y μ ν * Γ g μ ν l y) l x) := by
    intro l
    show pd (fun y => 1 / (2 * κ) * (Lag g y * (if l = σ then 1 else 0)
      - ∑ μ, ∑ ν, gd g σ y μ ν * Γ g μ ν l y)) l x = _
    rw [pd_const_mul ((hL1 l).fun_sub (hS l)), pd_sub (hL1 l) (hS l), pd_mul hLd (differentiableAt_const _),
      pd_const, pd_sum2 fun μ ν => (gd_d hU hC2 hdet hx σ μ ν).fun_mul (Γ_d hU hC2 hdet hx μ ν l)]
    ring
  have hid := eq784a_id hU hC2 hs hdet hx σ
  have hfe' : ∑ μ, ∑ ν, gd g σ x μ ν * L16a g μ ν x = -κ * ∑ μ, ∑ ν, gd g σ x μ ν * T μ ν x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by rw [hfe]; ring
  have hsum : ∑ l, pd (fun y => Tmix g T l σ y + t20a g κ l σ y) l x
      = ∑ l, pd (Tmix g T l σ) l x + 1 / 2 * ∑ μ, ∑ ν, gd g σ x μ ν * T μ ν x := by
    simp only [fun l => pd_add (hTm l) (ht l), Finset.sum_add_distrib, hpt, ← Finset.mul_sum,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show pd (Lag g) σ x - ∑ l, ∑ μ, ∑ ν, pd (fun y => gd g σ y μ ν * Γ g μ ν l y) l x
      = κ * ∑ μ, ∑ ν, gd g σ x μ ν * T μ ν x by linarith]
    field_simp
  rw [hsum]
  constructor <;> intro h <;> linarith

/-! ## (21), the first display of p. 785, (21a) -/

theorem eq21 : Eq21 := by
  intro U g hU hC2 hs hneg x hx
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hneg y hy).ne
  have hC1 := C1_of_C2 hU hC2
  have hG : ∀ y ∈ U, ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y :=
    fun y hy i j => (C2at hU hC2 hy i j).differentiableAt two_ne_zero
  set lgs : Pt → ℝ := fun z => Real.log (Real.sqrt (-(g z).det))
  -- Σ_μν g^{μν} Γ^α_μν = Σ_β ∂g^{αβ}/∂x_β + Σ_β g^{αβ} ∂lg√−g/∂x_β on U
  have hcon : ∀ y ∈ U, ∀ α, ∑ μ, ∑ ν, (g y)⁻¹ μ ν * Γ g μ ν α y
      = ∑ β, gd g β y α β + ∑ β, (g y)⁻¹ α β * pd lgs β y := by
    intro y hy α
    have h6 := fun β => (eq6 U g hU hC1 hs hneg y hy β).2.2
    simp only [lgs, Γ, chr, br, gd, pd_inv (M := g) hU hy (hG y hy) hdet, ← h6]
    exact alg_contract (fun a b => (g y)⁻¹ a b) (fun a b c => pd (fun z => g z a b) c y)
      (inv_symm (hs y hy)) (fun a b c => pd_symm hU hs hy a b c) α
  -- ∂ lg √−g/∂x_β is C¹
  have hlgs : ∀ β, DifferentiableAt ℝ (fun y => pd lgs β y) x := by
    intro β
    have hd : ContDiffAt ℝ 2 (fun y => -(g y).det) x := (contDiffAt_det (C2at hU hC2 hx)).neg
    have hpos : 0 < -(g x).det := neg_pos.mpr (hneg x hx)
    have hsq : ContDiffAt ℝ 2 (fun y => Real.sqrt (-(g y).det)) x := hd.sqrt hpos.ne'
    have hl : ContDiffAt ℝ 2 lgs x := hsq.log (Real.sqrt_pos.mpr hpos).ne'
    exact (contDiffAt_pd hl (by norm_num) β).differentiableAt one_ne_zero
  have hpm : ∀ μ ν α, pd (fun y => (g y)⁻¹ μ ν * Γ g μ ν α y) α x
      = (g x)⁻¹ μ ν * pd (Γ g μ ν α) α x + Γ g μ ν α x * gd g α x μ ν := fun μ ν α =>
    pd_mul (inv_d hU hC2 hdet hx μ ν) (Γ_d hU hC2 hdet hx μ ν α) α
  have hR : ∀ α, ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν * Γ g μ ν α y) α x
      = ∑ β, pd2 (fun z => (g z)⁻¹ α β) β α x
        + ∑ β, pd (fun y => (g y)⁻¹ α β * pd lgs β y) α x := by
    intro α
    rw [← pd_sum2 fun μ ν => (inv_d hU hC2 hdet hx μ ν).fun_mul (Γ_d hU hC2 hdet hx μ ν α),
      pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hx] with y hy using hcon y hy α) α,
      pd_add (DifferentiableAt.fun_sum fun β _ => gd_d hU hC2 hdet hx β α β)
        (DifferentiableAt.fun_sum fun β _ => (inv_d hU hC2 hdet hx α β).fun_mul (hlgs β)),
      pd_sum (fun β => gd_d hU hC2 hdet hx β α β),
      pd_sum (fun β => (inv_d hU hC2 hdet hx α β).fun_mul (hlgs β))]
    rfl
  have hQ : ∑ α, ∑ μ, ∑ ν, Γ g μ ν α x * gd g α x μ ν = 2 * Lag g x := by
    simp only [compat_field hU hC1 hs hdet hx, Lag_jet hU hC1 hs hdet hx]
    exact alg_lag (fun a b => (g x)⁻¹ a b) (fun a b c => Γ g a b c x) (inv_symm (hs x hx))
      (fun a b => funext fun c => Γ_symm hU hC1 hs hdet hx a b c)
  have hcomm : ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) β α x
      = ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) α β x :=
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      pd2_comm (inv_C2 hU hC2 hdet hx α β) β α
  have e1 : ∑ μ, ∑ ν, (g x)⁻¹ μ ν * L16a g μ ν x
      = ∑ α, ∑ μ, ∑ ν, (g x)⁻¹ μ ν * pd (Γ g μ ν α) α x + Lag g x := by
    rw [Lag_jet hU hC1 hs hdet hx]
    simp only [L16a, Fin.sum_univ_four]
    ring
  have hP : ∀ α, ∑ μ, ∑ ν, (g x)⁻¹ μ ν * pd (Γ g μ ν α) α x
      = ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν * Γ g μ ν α y) α x - ∑ μ, ∑ ν, Γ g μ ν α x * gd g α x μ ν := by
    intro α
    simp only [hpm, Finset.sum_add_distrib, add_sub_cancel_right]
  have hid : ∑ μ, ∑ ν, (g x)⁻¹ μ ν * L16a g μ ν x = lhs22 g x + lhs21a g x := by
    rw [e1]
    simp only [hP, Finset.sum_sub_distrib, hR, Finset.sum_add_distrib, hQ, hcomm, lhs22, lhs21a, lgs]
    ring
  refine ⟨hid, fun κ T hfe => ?_⟩
  rw [← hid]
  simp only [hfe, Tmix, Fin.sum_univ_four, inv_symm (hs x hx)]
  ring

theorem eq785a : Eq785a := by
  intro U g hU hC2 hs hdet x hx l μ
  have hC1 := C1_of_C2 hU hC2
  have hpm : ∀ ν α, pd (fun y => (g y)⁻¹ ν l * Γ g μ ν α y) α x
      = (g x)⁻¹ ν l * pd (Γ g μ ν α) α x + Γ g μ ν α x * gd g α x ν l := fun ν α =>
    pd_mul (inv_d hU hC2 hdet hx ν l) (Γ_d hU hC2 hdet hx μ ν α) α
  have hdiv : div785 g l μ x = ∑ α, ∑ ν, (g x)⁻¹ ν l * pd (Γ g μ ν α) α x
      + ∑ α, ∑ ν, Γ g μ ν α x * gd g α x ν l := by
    simp only [div785, hpm, Finset.sum_add_distrib]
  have hC : ∑ α, ∑ ν, Γ g μ ν α x * gd g α x ν l
      = ∑ ν, ∑ α, ∑ β, (g x)⁻¹ ν l * Γ g μ β α x * Γ g ν α β x
        + ∑ α, ∑ β, ∑ ν, (g x)⁻¹ ν β * Γ g ν μ α x * Γ g β α l x := by
    rw [Finset.sum_comm]
    simp only [compat_field hU hC1 hs hdet hx]
    exact alg785 (fun a b => (g x)⁻¹ a b) (fun a b c => Γ g a b c x) (inv_symm (hs x hx))
      (fun a b => funext fun c => Γ_symm hU hC1 hs hdet hx a b c) l μ
  have hid : ∑ ν, (g x)⁻¹ ν l * L16a g μ ν x
      = div785 g l μ x - ∑ α, ∑ β, ∑ ν, (g x)⁻¹ ν β * Γ g ν μ α x * Γ g β α l x := by
    have e1 : ∑ ν, (g x)⁻¹ ν l * L16a g μ ν x = ∑ α, ∑ ν, (g x)⁻¹ ν l * pd (Γ g μ ν α) α x
        + ∑ ν, ∑ α, ∑ β, (g x)⁻¹ ν l * Γ g μ β α x * Γ g ν α β x := by
      simp only [L16a, Fin.sum_univ_four]
      ring
    rw [e1, hdiv, hC]
    ring
  refine ⟨hid, fun κ T hfe => ?_⟩
  rw [← hid]
  simp only [hfe, Tmix, Fin.sum_univ_four]
  ring

theorem eq21a : Eq21a := by
  intro U g hU hC2 hs hneg κ T x hx hfe h22a
  have h := (eq21 U g hU hC2 hs hneg x hx).2 κ T hfe
  rw [h22a, zero_add] at h
  exact h

/-! ## (22) -/

/-- Schwarz for third derivatives: ∂_c ∂_b ∂_a f = ∂_a ∂_b ∂_c f. -/
theorem pd3_swap {f : Pt → ℝ} {U : Set Pt} {x : Pt} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ y ∈ U, ContDiffAt ℝ 3 f y) (a b c : Fin 4) :
    pd (pd (pd f a) b) c x = pd (pd (pd f c) b) a x := by
  have h2 : ∀ y ∈ U, ContDiffAt ℝ 2 f y := fun y hy => (hf y hy).of_le (by norm_num)
  have hpa : ContDiffAt ℝ 2 (pd f a) x := contDiffAt_pd (hf x hx) (by norm_num) a
  have hpc : ContDiffAt ℝ 2 (pd f c) x := contDiffAt_pd (hf x hx) (by norm_num) c
  have e1 : pd (pd (pd f a) b) c x = pd (pd (pd f a) c) b x := pd2_comm hpa b c
  have e2 : pd (pd (pd f a) c) b x = pd (pd (pd f c) a) b x :=
    pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hx] with y hy using pd2_comm (h2 y hy) a c) b
  have e3 : pd (pd (pd f c) a) b x = pd (pd (pd f c) b) a x := pd2_comm hpc a b
  rw [e1, e2, e3]

theorem eq22 : Eq22 := by
  intro U g hU hC3 hs hdet κ T hκ hfe x hx μ h20
  have hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U := fun μ ν => (hC3 μ ν).of_le (by norm_num)
  have hC1 := C1_of_C2 hU hC2
  have hC3at : ∀ y ∈ U, ∀ i j, ContDiffAt ℝ 3 (fun z => g z i j) y :=
    fun y hy i j => (hC3 i j).contDiffAt (hU.mem_nhds hy)
  have hI3 : ∀ y ∈ U, ∀ a b, ContDiffAt ℝ 3 (fun z => (g z)⁻¹ a b) y :=
    fun y hy a b => contDiffAt_inv (hC3at y hy) (hdet y hy) a b
  have hbr2 : ∀ y ∈ U, ∀ m n a, ContDiffAt ℝ 2 (br g m n a) y := by
    intro y hy m n a
    have hp : ∀ i j c, ContDiffAt ℝ 2 (pd (fun z => g z i j) c) y :=
      fun i j c => contDiffAt_pd (hC3at y hy i j) (by norm_num) c
    show ContDiffAt ℝ 2 (fun x => 1 / 2 * (pd (fun y => g y m a) n x + pd (fun y => g y n a) m x
      - pd (fun y => g y m n) a x)) y
    exact contDiffAt_const.mul (((hp m a n).add (hp n a m)).sub (hp m n a))
  have hΓ2 : ∀ y ∈ U, ∀ a b c, ContDiffAt ℝ 2 (Γ g a b c) y := by
    intro y hy a b c
    show ContDiffAt ℝ 2 (fun x => -∑ α, (g x)⁻¹ c α * br g a b α x) y
    exact (ContDiffAt.sum fun α _ => ((hI3 y hy c α).of_le (by norm_num)).mul (hbr2 y hy a b α)).neg
  -- W l ν α = g^{νλ} Γ^α_μν, the terms of the first sum of both p. 785 displays
  set W : Fin 4 → Fin 4 → Fin 4 → Pt → ℝ := fun l ν α y => (g y)⁻¹ ν l * Γ g μ ν α y with hWdef
  have hW2 : ∀ y ∈ U, ∀ l ν α, ContDiffAt ℝ 2 (W l ν α) y := fun y hy l ν α =>
    ((hI3 y hy ν l).of_le (by norm_num)).mul (hΓ2 y hy μ ν α)
  have hWd : ∀ y ∈ U, ∀ l ν α, DifferentiableAt ℝ (W l ν α) y :=
    fun y hy l ν α => (hW2 y hy l ν α).differentiableAt two_ne_zero
  have hWpd : ∀ y ∈ U, ∀ l ν α c, DifferentiableAt ℝ (pd (W l ν α) c) y :=
    fun y hy l ν α c => differentiableAt_pd (hW2 y hy l ν α) c
  set L' : Pt → ℝ := fun y => ∑ ρ, ∑ ν, ∑ α, ∑ β, (g y)⁻¹ ρ ν * Γ g ρ β α y * Γ g ν α β y with hL'def
  have hL'd : DifferentiableAt ℝ L' x :=
    DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun τ _ =>
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((inv_d hU hC2 hdet hx σ τ).fun_mul (Γ_d hU hC2 hdet hx σ β α)).fun_mul (Γ_d hU hC2 hdet hx τ α β)
  have hL' : L' =ᶠ[𝓝 x] Lag g := by
    filter_upwards [hU.mem_nhds hx] with y hy using (Lag_jet hU hC1 hs hdet hy).symm
  set F : Fin 4 → Pt → ℝ := fun l y => div785 g l μ y - 1 / 2 * (if l = μ then 1 else 0) * L' y
    with hFdef
  have hdivd : ∀ l, DifferentiableAt ℝ (fun y => div785 g l μ y) x := fun l =>
    DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun ν _ => hWpd x hx l ν α α
  have hFd : ∀ l, DifferentiableAt ℝ (F l) x := fun l => (hdivd l).fun_sub (hL'd.const_mul _)
  -- by the two displays of p. 785 at every point of U: T^λ_μ + t^λ_μ = −F_λ/κ
  have hev : ∀ l, (fun y => Tmix g T l μ y + t20a g κ l μ y) =ᶠ[𝓝 x] fun y => -(1 / κ) * F l y := by
    intro l
    filter_upwards [hU.mem_nhds hx] with y hy
    have h1 := (eq785a U g hU hC2 hs hdet y hy l μ).2 κ T (hfe y hy)
    have h2 := (eq785b U g hU hC1 hs hdet κ T hκ y hy l μ).mp h1
    simp only [hFdef, hL'def]
    rw [h2]
    field_simp
  have hF0 : ∑ l, pd (F l) l x = 0 := by
    have h := h20
    simp only [fun l => pd_eq_of_eventuallyEq (hev l) l, fun l => pd_const_mul (hFd l) (-(1 / κ)) l,
      ← Finset.mul_sum] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (neg_ne_zero.mpr (one_div_ne_zero hκ))
    · exact h'
  have hsumF : ∑ l, pd (F l) l x = ∑ l, ∑ α, ∑ ν, pd2 (W l ν α) α l x - 1 / 2 * pd (Lag g) μ x := by
    have hpdF : ∀ l, pd (F l) l x
        = ∑ α, ∑ ν, pd2 (W l ν α) α l x - 1 / 2 * (if l = μ then 1 else 0) * pd (Lag g) l x := by
      intro l
      show pd (fun y => div785 g l μ y - 1 / 2 * (if l = μ then 1 else 0) * L' y) l x = _
      rw [pd_sub (hdivd l) (hL'd.const_mul _), pd_const_mul hL'd, pd_eq_of_eventuallyEq hL' l]
      congr 1
      exact pd_sum2 (fun α ν => hWpd x hx l ν α α) l
    simp only [hpdF, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- Σ_λα ∂_λ ∂_α (g^{νλ} Γ^α_μν), symmetrized by the compatibility relation
  have hYat : ∀ y ∈ U, ∀ l α, (fun z => gd g μ z l α) =ᶠ[𝓝 y] fun z => ∑ ν, (W l ν α z + W α ν l z) := by
    intro y hy l α
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [compat_field hU hC1 hs hdet hz μ l α]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [hWdef]
    rw [inv_symm (hs z hz) l ν]
    ring
  have hpd2Y : ∀ l α, pd2 (fun y => gd g μ y l α) α l x
      = ∑ ν, (pd2 (W l ν α) α l x + pd2 (W α ν l) α l x) := by
    intro l α
    have h1 : pd (fun y => gd g μ y l α) α =ᶠ[𝓝 x]
        fun y => ∑ ν, (pd (W l ν α) α y + pd (W α ν l) α y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [pd_eq_of_eventuallyEq (hYat y hy l α), pd_sum (fun ν => (hWd y hy l ν α).fun_add (hWd y hy α ν l))]
      exact Finset.sum_congr rfl fun ν _ => pd_add (hWd y hy l ν α) (hWd y hy α ν l) α
    show pd (pd (fun y => gd g μ y l α) α) l x = _
    rw [pd_eq_of_eventuallyEq h1, pd_sum (fun ν => (hWpd x hx l ν α α).fun_add (hWpd x hx α ν l α))]
    exact Finset.sum_congr rfl fun ν _ => pd_add (hWpd x hx l ν α α) (hWpd x hx α ν l α) l
  have hsym : ∑ l, ∑ α, ∑ ν, pd2 (W α ν l) α l x = ∑ l, ∑ α, ∑ ν, pd2 (W l ν α) α l x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
      fun ν _ => pd2_comm (hW2 x hx a ν b) a b
  -- ∂/∂x_μ of the bracket of (22)
  have hlhs : pd (lhs22 g) μ x
      = ∑ a, ∑ b, pd (pd (pd (fun z => (g z)⁻¹ a b) a) b) μ x - pd (Lag g) μ x := by
    have hp2d : ∀ a b, DifferentiableAt ℝ (pd2 (fun z => (g z)⁻¹ a b) a b) x := fun a b =>
      (contDiffAt_pd (m := 1) (contDiffAt_pd (m := 2) (hI3 x hx a b) (by norm_num) a) (by norm_num) b).differentiableAt
        one_ne_zero
    show pd (fun y => ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) α β y - Lag g y) μ x = _
    rw [pd_sub (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => hp2d a b)
      (Lag_d hU hC2 hs hdet hx), pd_sum2 hp2d]
    rfl
  have h3 : ∀ a b, pd (pd (pd (fun z => (g z)⁻¹ a b) a) b) μ x = pd2 (fun y => gd g μ y a b) b a x :=
    fun a b => by rw [pd3_swap hU hx (fun y hy => hI3 y hy a b) a b μ]; rfl
  have hfin : pd (lhs22 g) μ x = 2 * ∑ l, pd (F l) l x := by
    rw [hlhs, hsumF]
    simp only [h3, hpd2Y, Finset.sum_add_distrib, hsym]
    ring
  rw [hfin, hF0, mul_zero]

/-! ## The first display of p. 784 with its right side

`Eq784a` states the identity of the first display with Σ g^{μν}_σ · (left side of (16a)) on the right. The paper's
display has −κ Σ T_μν g^{μν}_σ there, which is that sum where (16a) holds at x. This corollary states the printed
form. -/

theorem eq784a_display (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hdet : ∀ y ∈ U, (g y).det ≠ 0) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) (hx : x ∈ U)
    (hfe : ∀ a b, L16a g a b x = -κ * T a b x) (σ : Fin 4) :
    ∑ α, ∑ μ, ∑ ν, pd (fun y => gd g σ y μ ν * Γ g μ ν α y) α x - pd (Lag g) σ x
      = -κ * ∑ μ, ∑ ν, T μ ν x * gd g σ x μ ν := by
  rw [eq784a U g hU hC2 hs hdet x hx σ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hfe]
  ring

end Einstein1915.Nov4
