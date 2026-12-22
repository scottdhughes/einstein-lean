import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Hamilton1916.Statements51
import EinsteinFormal.Hamilton1916.Statements51b
import EinsteinFormal.Energiesatz1918.Proofs53

/-!
# Proofs for *Hamiltonsches Prinzip und allgemeine Relativitätstheorie* (1916), (2), (3), (11)–(15), leg 51

The four Props of `Statements51.lean` (the jet level), in four parts. Four lemmas stand first, before the parts:
`symE_symm`, `symE3_symm`, `sum_symE3` and `dFd_eq_dGg` (∂𝔊*/∂g^{μν}_α of `Defs51.lean` is leg 53's closed form `dGg`).
Part E uses the two jet lemmas of Part D (`differentiableAt_GsG`, `hasDerivAt_GsG_line`). Each part keeps its own opens.

* The jet lemmas and (13) (Part D): 𝔊* is differentiable jointly in (g^{μν}, g^{μν}_α) at every jet with det < 0
  (`differentiableAt_GsG`), and its derivative along a line with symmetric directions is Σ ∂𝔊*/∂g^{μν} A_μν + Σ
  ∂𝔊*/∂g^{μν}_c B_cμν (`hasDerivAt_GsG_line`, through the symmetric unit directions, `jd_sum_symE`, `jd_sum_symE3`); the
  derivative of √−g along a line (`jd_sG_line`); the contractions of the variations (11), (12) with symmetric
  coefficients (`jd_dG11_contraction`, `jd_dD12_contraction`, `jd_trace_dG11`) and the regrouping into S^ν_σ of (14)
  (`jd_variation_identity`); `eq13`. The hypotheses ϰ ≠ 0 and the symmetry of the second derivatives of Δx are not used
  (with ϰ = 0, Lean's 1/0 = 0 makes both sides 0).
* (15) (Part E): the jet of the system x′ = Ax (`Dlin`) carries ∂g_μν, [μν, α] and {μν, α} by the laws of a tensor of
  rank three (`je_dlow_lin`, `je_br_lin`, `je_chr_lin_matrix`), so the bracket P is invariant (`je_PG_lin`, through
  traces of similar matrices) and √−g is divided by |det A| (`je_sG_lin`), part (B); along A = 1 + εM the derivative at
  ε = 0 of the jet is the variation ((11), (12)) with ∂²Δx = 0 (`je_Glin_line`, `je_Dlin_line`), and with
  `hasDerivAt_GsG_line` and Part D's identity the left side of (13) is Σ S^ν_σ M_σν, whose vanishing for every M is
  S^ν_σ = 0 (`je_GsG_lin`, `je_S14_zero`), part (A); the witness of part (C), G = diag(−1, −1, −1, 1), D 0 0 0 = 1, ddx
  0 1 1 = 1, with derivative −1/2 (`je_noninvariant`); `eq15`.
* (2) and (3) (Part A): the partial integration as a pointwise identity (`ja_eq2_pointwise`) and ∫ ∂f/∂x_c = 0 over the
  whole space for every C¹ f of compact support (`ja_integral_pd_eq_zero`); `eq2`.
* (11) and (12) (Part C): the Jacobian of x′ = x + εξ(x), its inverse and their derivatives in ε (`jc_jac_deriv`,
  `jc_jac_inv_deriv`), the carried contravariant tensor and its coordinate derivative (`jc_tensor_deriv`,
  `jc_pd_tensor_deriv`), and the explicit witness of the second-derivative term (`jc_pd_xi0`, `jc_jac_xi0_phi`);
  `eq11_12`.

`#print axioms` of each of the four and of the two jet lemmas: `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd pd2 ΓJ)
open Einstein1916.Grundlage (gup sqrtg chr23 B43 B44)
open Einstein1918.Energiesatz (sG PG GsG chrG dGg gupd Pbr S23 t19 t1 t2 Ucx Gstar dl eqJet23_jet eqJet23_field
  dGg_symm)

/-! The next four lemmas stand before the parts. `dFd_eq_dGg`: ∂𝔊*/∂g^{μν}_α of Defs51 is leg 53's closed form `dGg`. -/

theorem symE_symm (μ ν b c : Fin 4) : symE μ ν b c = symE μ ν c b := by
  simp only [symE, Matrix.of_apply]
  rw [add_comm]
  arith_congr <;> exact if_congr and_comm rfl rfl

theorem symE3_symm (α μ ν : Fin 4) : ∀ a b c, symE3 α μ ν a b c = symE3 α μ ν a c b := by
  intro a b c
  simp only [symE3, symE_symm μ ν b c]

theorem sum_symE3 (F : Fin 4 → Fin 4 → Fin 4 → ℝ) (α μ ν : Fin 4) :
    ∑ a, ∑ b, ∑ c, F b c a * symE3 α μ ν a b c = 1 / 2 * F μ ν α + 1 / 2 * F ν μ α := by
  have h1 : ∀ a, ∑ b, ∑ c, F b c a * symE3 α μ ν a b c
      = if a = α then ∑ b, ∑ c, F b c a * symE μ ν b c else 0 := by
    intro a; by_cases h : a = α <;> simp [symE3, h]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∀ b c, F b c α * symE μ ν b c = (if b = μ then (if c = ν then 1 / 2 * F b c α else 0) else 0)
      + (if b = ν then (if c = μ then 1 / 2 * F b c α else 0) else 0) := by
    intro b c; simp only [symE, Matrix.of_apply, ite_and]; split_ifs <;> ring
  simp only [h2, Finset.sum_add_distrib]
  have h3 : ∀ (p q : Fin 4) (f : Fin 4 → Fin 4 → ℝ),
      ∑ b, ∑ c, (if b = p then (if c = q then f b c else 0) else 0) = f p q := by
    intro p q f
    rw [Finset.sum_eq_single p (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [h3 μ ν (fun b c => 1 / 2 * F b c α), h3 ν μ (fun b c => 1 / 2 * F b c α)]

theorem dFd_eq_dGg (κ lam : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν α : Fin 4)
    (hκ : κ ≠ 0) (hG : G.det < 0) (hGs : ∀ μ ν, G μ ν = G ν μ) (hD : ∀ α μ ν, D α μ ν = D α ν μ) :
    dFd (GsG κ lam) G D μ ν α = dGg κ G D μ ν α := by
  have h := eqJet23_jet κ lam G D (symE3 α μ ν) hκ hG hGs hD (symE3_symm α μ ν)
  have hf : (fun ε : ℝ => GsG κ lam G (D + ε • symE3 α μ ν))
      = fun ε : ℝ => GsG κ lam G (fun a b c => D a b c + ε * symE3 α μ ν a b c) := by
    funext ε; rfl
  unfold dFd
  rw [hf, h.deriv, sum_symE3 (fun μ' ν' α' => dGg κ G D μ' ν' α') α μ ν, dGg_symm κ G D hGs hD ν μ α]
  ring

/-! ## D: the two jet lemmas and (13) -/

section PartD

/-- 𝔊* is differentiable, jointly in the g^{μν} and the g^{μν}_α, at every jet with |g^{μν}| < 0. -/
theorem differentiableAt_GsG (κ lam : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hG : G.det < 0) :
    DifferentiableAt ℝ
      (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => GsG κ lam (Matrix.of p.1) p.2) (G, D) := by
  have hg : ∀ i j, DifferentiableAt ℝ (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => (Matrix.of p.1) i j) (G, D) := by
    intro i j
    change DifferentiableAt ℝ (fun p : (Fin 4 → Fin 4 → ℝ) ×
      (Fin 4 → Fin 4 → Fin 4 → ℝ) => p.1 i j) (G, D)
    fun_prop
  have hd : ∀ c i j, DifferentiableAt ℝ (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => p.2 c i j) (G, D) := by
    intro c i j
    fun_prop
  have hi := Einstein1916.Grundlage.differentiableAt_inv4 hg hG.ne
  have ht := Einstein1916.Grundlage.differentiableAt_det hg
  have hs : DifferentiableAt ℝ (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => sG (Matrix.of p.1)) (G, D) := by
    simp only [sG, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact (ht.inv hG.ne).neg.sqrt (neg_ne_zero.mpr (inv_ne_zero hG.ne))
  have hl : ∀ c m n, DifferentiableAt ℝ
      (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) =>
        Einstein1915.Nov4.dlow (Matrix.of p.1) p.2 c m n) (G, D) := by
    intro c m n
    exact (DifferentiableAt.fun_sum fun s _ => DifferentiableAt.fun_sum fun t _ =>
      ((hd c s t).mul (hi s m)).mul (hi t n)).neg
  have hb : ∀ μ ν α, DifferentiableAt ℝ
      (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) =>
        Einstein1915.Nov4.brJ (Matrix.of p.1) p.2 μ ν α) (G, D) := by
    intro μ ν α
    exact (((hl ν μ α).add (hl μ ν α)).sub (hl α μ ν)).const_mul (1 / 2)
  have hc : ∀ μ ν α, DifferentiableAt ℝ
      (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => chrG (Matrix.of p.1) p.2 μ ν α) (G, D) := by
    intro μ ν α
    exact (DifferentiableAt.fun_sum fun a _ => (hg α a).mul (hb μ ν a)).neg.neg
  have hp : DifferentiableAt ℝ (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => PG (Matrix.of p.1) p.2) (G, D) := by
    exact DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        (hg μ ν).mul (((hc μ α β).mul (hc ν β α)).sub ((hc μ ν α).mul (hc α β β)))
  exact ((hs.mul hp).const_mul (1 / κ)).add (hs.const_mul (2 * lam / κ))

lemma jd_sum_symE (A : Fin 4 → Fin 4 → ℝ) (hA : ∀ μ ν, A μ ν = A ν μ) :
    (∑ μ, ∑ ν, A μ ν • (fun a b => symE μ ν a b)) = A := by
  ext a b
  simp [symE, Finset.sum_apply, smul_eq_mul, mul_add, ite_and,
    Finset.sum_add_distrib]
  rw [hA b a]
  ring

lemma jd_sum_symE3 (B : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hB : ∀ c μ ν, B c μ ν = B c ν μ) :
    (∑ c, ∑ μ, ∑ ν, B c μ ν • symE3 c μ ν) = B := by
  ext a b c
  simp [symE3, symE, Finset.sum_apply, smul_eq_mul, mul_add, ite_and,
    Finset.sum_add_distrib]
  rw [hB a c b]
  ring

lemma jd_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun ε : ℝ => f (x + ε • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun ε : ℝ => x + ε • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  simpa only [Function.comp_def] using
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

lemma jd_of_eta (G : Matrix (Fin 4) (Fin 4) ℝ) : Matrix.of (fun i j => G i j) = G := by
  ext i j
  rfl

lemma jd_of_line (G : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → Fin 4 → ℝ) (ε : ℝ) :
    Matrix.of ((fun i j => G i j) + ε • a) = G + ε • Matrix.of a := by
  ext i j
  rfl

/-- The derivative of 𝔊* along a line of the jet with symmetric directions (A, B): Σ ∂𝔊*/∂g^{μν} A_μν +
Σ ∂𝔊*/∂g^{μν}_c B_cμν. -/
theorem hasDerivAt_GsG_line (κ lam : ℝ) (G A : Matrix (Fin 4) (Fin 4) ℝ) (D B : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hG : G.det < 0) (hA : ∀ μ ν, A μ ν = A ν μ) (hB : ∀ c μ ν, B c μ ν = B c ν μ) :
    HasDerivAt (fun ε : ℝ => GsG κ lam (G + ε • A) (D + ε • B))
      (∑ μ, ∑ ν, dFg (GsG κ lam) G D μ ν * A μ ν + ∑ c, ∑ μ, ∑ ν, dFd (GsG κ lam) G D μ ν c * B c μ ν) 0 := by
  let F : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ :=
    fun p => GsG κ lam (Matrix.of p.1) p.2
  let L := fderiv ℝ F (G, D)
  have hline (a : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → Fin 4 → Fin 4 → ℝ) :
      HasDerivAt (fun ε : ℝ => F (((fun i j => G i j), D) + ε • (a, b))) (L (a, b)) 0 :=
    jd_line F (G, D) (a, b) (differentiableAt_GsG κ lam G D hG)
  have hg : ∀ μ ν, dFg (GsG κ lam) G D μ ν = L ((fun i j => symE μ ν i j), 0) := by
    intro μ ν
    simpa only [F, dFg, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero, jd_of_line, jd_of_eta] using
      (hline (fun i j => symE μ ν i j) 0).deriv
  have hd : ∀ c μ ν, dFd (GsG κ lam) G D μ ν c = L (0, symE3 c μ ν) := by
    intro c μ ν
    simpa only [F, dFd, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Matrix.of_zero, smul_zero, add_zero, jd_of_eta] using
      (hline 0 (symE3 c μ ν)).deriv
  have hv : ((fun i j => A i j), B) =
      (∑ μ, ∑ ν, A μ ν • ((fun i j => symE μ ν i j), (0 : Fin 4 → Fin 4 → Fin 4 → ℝ))) +
      (∑ c, ∑ μ, ∑ ν, B c μ ν • ((0 : Fin 4 → Fin 4 → ℝ), symE3 c μ ν)) := by
    apply Prod.ext
    · simpa only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Prod.fst_zero,
        smul_zero, Finset.sum_const_zero, add_zero] using (jd_sum_symE (fun i j => A i j) hA).symm
    · simpa only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Prod.snd_zero,
        smul_zero, Finset.sum_const_zero, zero_add] using (jd_sum_symE3 B hB).symm
  have heq : L ((fun i j => A i j), B) =
      ∑ μ, ∑ ν, dFg (GsG κ lam) G D μ ν * A μ ν +
      ∑ c, ∑ μ, ∑ ν, dFd (GsG κ lam) G D μ ν c * B c μ ν := by
    rw [hv, map_add]
    simp only [map_sum, map_smul, smul_eq_mul, ← hg, ← hd, mul_comm]
  have h := hline (fun i j => A i j) B
  rw [heq] at h
  simpa only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    jd_of_line, jd_of_eta] using h

lemma jd_sG_line (G A : Matrix (Fin 4) (Fin 4) ℝ) (hG : G.det < 0) :
    HasDerivAt (fun ε : ℝ => sG (G + ε • A))
      (-1 / 2 * sG G * (∑ i, ∑ j, G⁻¹ j i * A i j)) 0 := by
  have he (i j : Fin 4) : HasDerivAt (fun ε : ℝ => (G + ε • A) i j) (A i j) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (A i j)).const_add (G i j)
  have hef (i j : Fin 4) : fderiv ℝ (fun ε : ℝ => (G + ε • A) i j) 0 1 = A i j :=
    (he i j).deriv
  have ht : HasDerivAt (fun ε : ℝ => (G + ε • A).det)
      (∑ i, ∑ j, G.adjugate j i * A i j) 0 := by
    simpa only [zero_smul, add_zero, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hef] using
      (Einstein1916.Grundlage.hasFDerivAt_det (fun i j => (he i j).differentiableAt)).hasDerivAt
  have ht' : HasDerivAt (fun ε : ℝ => (G + ε • A).det)
      (G.det * ∑ i, ∑ j, G⁻¹ j i * A i j) 0 := by
    simpa only [Einstein1915.Nov4.adjugate_apply_eq hG.ne, mul_sum, mul_assoc] using ht
  have hp : 0 < -(G.det)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hG)
  have hs : sG G ≠ 0 := by
    simpa only [sG, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] using (Real.sqrt_pos.mpr hp).ne'
  have hsq : sG G ^ 2 = -(G.det)⁻¹ := by
    simpa only [sG, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] using Real.sq_sqrt hp.le
  have h := ((ht'.inv (by simpa using hG.ne)).neg).sqrt (by simpa using hp.ne')
  have hc : -(-(G.det * ∑ i, ∑ j, G⁻¹ j i * A i j) / G.det ^ 2) / (2 * sG G) =
      -1 / 2 * sG G * (∑ i, ∑ j, G⁻¹ j i * A i j) := by
    calc
      _ = (∑ i, ∑ j, G⁻¹ j i * A i j) * (G.det)⁻¹ / (2 * sG G) := by
        field_simp [hs, hG.ne]
      _ = _ := by
        rw [show (G.det)⁻¹ = -(sG G ^ 2) by linarith [hsq]]
        field_simp [hs]
  have hn : HasDerivAt (fun ε : ℝ => sG (G + ε • A))
      (-(-(G.det * ∑ i, ∑ j, G⁻¹ j i * A i j) / G.det ^ 2) / (2 * sG G)) 0 := by
    simpa only [sG, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', zero_smul, add_zero,
      Pi.neg_apply, Pi.inv_apply] using h
  rwa [hc] at hn

lemma jd_sym_contraction (H V : Fin 4 → Fin 4 → ℝ) (hH : ∀ μ ν, H μ ν = H ν μ) :
    ∑ μ, ∑ ν, H μ ν * (V μ ν + V ν μ) = 2 * ∑ μ, ∑ ν, H μ ν * V μ ν := by
  simp only [mul_add, sum_add_distrib]
  have hv : ∑ μ, ∑ ν, H μ ν * V ν μ = ∑ μ, ∑ ν, H μ ν * V μ ν := by
    rw [sum_comm]
    exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by rw [hH ν μ]
  rw [hv]
  ring

lemma jd_trace_dG11 (G dx : Matrix (Fin 4) (Fin 4) ℝ) (hG : G.det ≠ 0)
    (hGs : ∀ μ ν, G μ ν = G ν μ) :
    ∑ μ, ∑ ν, G⁻¹ ν μ * dG11 G dx μ ν = 2 * ∑ σ, dx σ σ := by
  have hi (ν α : Fin 4) : ∑ μ, G⁻¹ ν μ * G μ α = if ν = α then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M ν α)
        (Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG))
  simp only [dG11, Matrix.of_apply, sum_add_distrib]
  rw [jd_sym_contraction (fun μ ν => G⁻¹ ν μ) (fun μ ν => ∑ α, G μ α * dx ν α)
    (fun μ ν => Einstein1915.Nov4.inv_symm hGs ν μ)]
  arith_congr
  calc
    _ = ∑ ν, ∑ α, (∑ μ, G⁻¹ ν μ * G μ α) * dx ν α := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun ν _ => by
        rw [sum_comm]
        exact sum_congr rfl fun α _ => sum_congr rfl fun μ _ => by ring
    _ = _ := by simp [hi]

lemma jd_symE_swap (μ ν : Fin 4) : symE μ ν = symE ν μ := by
  ext a b
  simp only [symE, Matrix.of_apply, add_comm]

lemma jd_dFg_symm (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    dFg F G D μ ν = dFg F G D ν μ := by
  unfold dFg
  rw [jd_symE_swap μ ν]

lemma jd_dFd_symm (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (c μ ν : Fin 4) :
    dFd F G D μ ν c = dFd F G D ν μ c := by
  have hs : symE3 c μ ν = symE3 c ν μ := by
    funext a b d
    simp only [symE3, jd_symE_swap μ ν]
  unfold dFd
  rw [hs]

lemma jd_dG11_contraction (H : Fin 4 → Fin 4 → ℝ) (G dx : Matrix (Fin 4) (Fin 4) ℝ)
    (hH : ∀ μ ν, H μ ν = H ν μ) :
    ∑ μ, ∑ ν, H μ ν * dG11 G dx μ ν =
      ∑ σ, ∑ ν, (2 * ∑ μ, H μ σ * G μ ν) * dx σ ν := by
  simp only [dG11, Matrix.of_apply, sum_add_distrib]
  rw [jd_sym_contraction H (fun μ ν => ∑ α, G μ α * dx ν α) hH]
  simp only [mul_sum, sum_mul]
  rw [Einstein1916.Grundlage.sum_rot3]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun ν _ => sum_congr rfl fun μ _ => by ring

lemma jd_sum4_cdba (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  rw [Einstein1916.Grundlage.sum_swap_pairs]
  exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_comm

lemma jd_sum4_dabc (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  rw [Einstein1916.Grundlage.sum_swap_pairs, sum_comm]
  exact sum_congr rfl fun d _ => Einstein1916.Grundlage.sum_rot3 _

lemma jd_dD12_contraction (K : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (G dx : Matrix (Fin 4) (Fin 4) ℝ) (D ddx : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hK : ∀ c μ ν, K c μ ν = K c ν μ) :
    ∑ c, ∑ μ, ∑ ν, K c μ ν * dD12 G D dx ddx c μ ν =
      (∑ σ, ∑ ν, (2 * ∑ μ, ∑ α, K α μ σ * D α μ ν - ∑ μ, ∑ α, K ν μ α * D σ μ α) * dx σ ν) +
      2 * ∑ μ, ∑ σ, ∑ α, ∑ ν, K α μ σ * G μ ν * ddx σ ν α := by
  have hdec (c μ ν : Fin 4) : dD12 G D dx ddx c μ ν =
      (∑ α, (D c μ α * dx ν α + G μ α * ddx ν α c)) +
      (∑ α, (D c ν α * dx μ α + G ν α * ddx μ α c)) - ∑ α, D α μ ν * dx α c := by
    simp only [dD12, sum_add_distrib]
    ring
  have hsym (c : Fin 4) := jd_sym_contraction (K c)
    (fun μ ν => ∑ α, (D c μ α * dx ν α + G μ α * ddx ν α c)) (hK c)
  have hmain : (∑ c, ∑ μ, ∑ ν, K c μ ν * dD12 G D dx ddx c μ ν) =
      2 * (∑ c, ∑ μ, ∑ ν, ∑ α, K c μ ν * D c μ α * dx ν α) +
      2 * (∑ c, ∑ μ, ∑ ν, ∑ α, K c μ ν * G μ α * ddx ν α c) -
      (∑ c, ∑ μ, ∑ ν, ∑ α, K c μ ν * D α μ ν * dx α c) := by
    simp only [hdec, mul_sub, sum_sub_distrib, hsym]
    simp only [mul_sum, mul_add, sum_add_distrib, mul_assoc]
  have h1 : (∑ c, ∑ μ, ∑ ν, ∑ α, K c μ ν * D c μ α * dx ν α) =
      ∑ σ, ∑ ν, (∑ μ, ∑ α, K α μ σ * D α μ ν) * dx σ ν := by
    simp only [sum_mul]
    exact jd_sum4_cdba _
  have h2 : (∑ c, ∑ μ, ∑ ν, ∑ α, K c μ ν * G μ α * ddx ν α c) =
      ∑ μ, ∑ σ, ∑ α, ∑ ν, K α μ σ * G μ ν * ddx σ ν α :=
    Einstein1916.Grundlage.sum_rot3 _
  have h3 : (∑ c, ∑ μ, ∑ ν, ∑ α, K c μ ν * D α μ ν * dx α c) =
      ∑ σ, ∑ ν, (∑ μ, ∑ α, K ν μ α * D σ μ α) * dx σ ν := by
    simp only [sum_mul]
    exact jd_sum4_dabc _
  rw [hmain, h1, h2, h3]
  simp only [sub_mul, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]
  ring

lemma jd_variation_identity
    (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G dx : Matrix (Fin 4) (Fin 4) ℝ) (D ddx : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ μ, ∑ ν, dFg F G D μ ν * dG11 G dx μ ν) +
      (∑ c, ∑ μ, ∑ ν, dFd F G D μ ν c * dD12 G D dx ddx c μ ν) + F G D * (∑ σ, dx σ σ) =
      (∑ σ, ∑ ν, S14 F G D ν σ * dx σ ν) +
      2 * ∑ μ, ∑ σ, ∑ α, ∑ ν, dFd F G D μ σ α * G μ ν * ddx σ ν α := by
  rw [jd_dG11_contraction _ G dx (jd_dFg_symm F G D),
    jd_dD12_contraction (fun c μ ν => dFd F G D μ ν c) G dx D ddx (jd_dFd_symm F G D)]
  simp only [S14, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  have ht : (∑ σ, ∑ ν, F G D * dl ν σ * dx σ ν) = F G D * ∑ σ, dx σ σ := by
    simp [dl, mul_sum]
  rw [ht]
  ring

/-- (13) with (14), p. 1114. -/
theorem eq13 : Eq13 := by
  intro κ lam G D dx ddx _hκ hG hGs hD _hddx
  have hA (μ ν : Fin 4) : dG11 G dx μ ν = dG11 G dx ν μ := by
    simp only [dG11, Matrix.of_apply]
    exact sum_congr rfl fun α _ => add_comm _ _
  have hB (c μ ν : Fin 4) : dD12 G D dx ddx c μ ν = dD12 G D dx ddx c ν μ := by
    simp only [dD12]
    apply congrArg₂ (fun a b : ℝ => a - b)
    · exact sum_congr rfl fun α _ => by ring
    · exact sum_congr rfl fun α _ => by rw [hD α μ ν]
  have hf := hasDerivAt_GsG_line κ lam G (dG11 G dx) D (dD12 G D dx ddx) hG hA hB
  have hs : HasDerivAt (fun ε : ℝ => sG (G + ε • dG11 G dx))
      (-sG G * ∑ σ, dx σ σ) 0 := by
    have h := jd_sG_line G (dG11 G dx) hG
    rw [jd_trace_dG11 G dx hG.ne hGs] at h
    convert h using 1
    ring
  have hn : sG G ≠ 0 := by
    simpa only [sG, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] using
      (Real.sqrt_pos.mpr (neg_pos.mpr (inv_lt_zero.mpr hG))).ne'
  have ht : HasDerivAt
      (fun ε : ℝ => sG G * (GsG κ lam (G + ε • dG11 G dx) (D + ε • dD12 G D dx ddx) /
        sG (G + ε • dG11 G dx)))
      ((∑ μ, ∑ ν, dFg (GsG κ lam) G D μ ν * dG11 G dx μ ν) +
        (∑ c, ∑ μ, ∑ ν, dFd (GsG κ lam) G D μ ν c * dD12 G D dx ddx c μ ν) +
        GsG κ lam G D * (∑ σ, dx σ σ)) 0 := by
    convert (hf.div hs (by simpa only [zero_smul, add_zero] using hn)).const_mul (sG G) using 1
    simp only [zero_smul, add_zero]
    field_simp [hn]
    ring
  rwa [jd_variation_identity (GsG κ lam) G dx D ddx] at ht

end PartD

/-! ## E: (15) -/

section PartE

open scoped Matrix.Norms.Elementwise

lemma je_inv_congr (G A : Matrix (Fin 4) (Fin 4) ℝ) :
    (A * G * Aᵀ)⁻¹ = A⁻¹ᵀ * G⁻¹ * A⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    Matrix.mul_assoc]

lemma je_Dlin_matrix (A : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (c : Fin 4) :
    Matrix.of (Dlin A D c) = ∑ e, A⁻¹ e c • (A * Matrix.of (D e) * Aᵀ) := by
  ext μ ν
  simp only [Dlin, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Einstein1916.Grundlage.sum_rot3']
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

lemma je_dlow_matrix (G : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (c : Fin 4) :
    Matrix.of (Einstein1915.Nov4.dlow G D c) = -(G⁻¹ᵀ * Matrix.of (D c) * G⁻¹) := by
  ext m n
  simp only [Einstein1915.Nov4.dlow, Matrix.of_apply, Matrix.neg_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  arith_congr
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

lemma je_dlow_lin (G A : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hA : A.det ≠ 0) (c m n : Fin 4) :
    Einstein1915.Nov4.dlow (A * G * Aᵀ) (Dlin A D) c m n =
      ∑ e, ∑ p, ∑ q, A⁻¹ e c * A⁻¹ p m * A⁻¹ q n *
        Einstein1915.Nov4.dlow G D e p q := by
  have hAI := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hT : Aᵀ * A⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hAI, Matrix.transpose_one]
  have hm : Matrix.of (Einstein1915.Nov4.dlow (A * G * Aᵀ) (Dlin A D) c) =
      ∑ e, A⁻¹ e c • (A⁻¹ᵀ * Matrix.of (Einstein1915.Nov4.dlow G D e) * A⁻¹) := by
    rw [je_dlow_matrix, je_Dlin_matrix, je_inv_congr]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_neg_distrib,
      ← smul_neg, je_dlow_matrix, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc A⁻¹ A, hAI, Matrix.one_mul,
      ← Matrix.mul_assoc Aᵀ A⁻¹ᵀ, hT]
  have hh := congrFun (congrFun hm m) n
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum] at hh
  rw [hh]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

lemma je_br_lin (G A : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hA : A.det ≠ 0) (μ ν α : Fin 4) :
    Einstein1915.Nov4.brJ (A * G * Aᵀ) (Dlin A D) μ ν α =
      ∑ p, ∑ q, ∑ r, A⁻¹ p μ * A⁻¹ q ν * A⁻¹ r α * Einstein1915.Nov4.brJ G D p q r := by
  simp only [Einstein1915.Nov4.brJ, je_dlow_lin G A D hA,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
  have h1 : (∑ e, ∑ p, ∑ q, (1 / 2 : ℝ) * (A⁻¹ e ν * A⁻¹ p μ * A⁻¹ q α *
      Einstein1915.Nov4.dlow G D e p q)) =
      ∑ p, ∑ q, ∑ r, A⁻¹ p μ * A⁻¹ q ν * A⁻¹ r α * (1 / 2 * Einstein1915.Nov4.dlow G D q p r) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => by ring
  have h2 : (∑ e, ∑ p, ∑ q, (1 / 2 : ℝ) * (A⁻¹ e μ * A⁻¹ p ν * A⁻¹ q α *
      Einstein1915.Nov4.dlow G D e p q)) =
      ∑ p, ∑ q, ∑ r, A⁻¹ p μ * A⁻¹ q ν * A⁻¹ r α * (1 / 2 * Einstein1915.Nov4.dlow G D p q r) := by
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => by ring
  have h3 : (∑ e, ∑ p, ∑ q, (1 / 2 : ℝ) * (A⁻¹ e α * A⁻¹ p μ * A⁻¹ q ν *
      Einstein1915.Nov4.dlow G D e p q)) =
      ∑ p, ∑ q, ∑ r, A⁻¹ p μ * A⁻¹ q ν * A⁻¹ r α * (1 / 2 * Einstein1915.Nov4.dlow G D r p q) := by
    rw [Einstein1916.Grundlage.sum_rot3]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => by ring
  linear_combination h1 + h2 - h3

lemma je_br_lin_matrix (G A : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hA : A.det ≠ 0) (μ : Fin 4) :
    (Matrix.of fun r q => Einstein1915.Nov4.brJ (A * G * Aᵀ) (Dlin A D) μ q r) =
      ∑ p, A⁻¹ p μ • (A⁻¹ᵀ * (Matrix.of fun r q => Einstein1915.Nov4.brJ G D p q r) * A⁻¹) := by
  ext r q
  simp only [Matrix.of_apply, je_br_lin G A D hA, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma je_chr_matrix (G : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ : Fin 4) :
    (Matrix.of fun r q => chrG G D μ q r) =
      G * (Matrix.of fun r q => Einstein1915.Nov4.brJ G D μ q r) := by
  ext r q
  simp only [Matrix.of_apply, chrG, ΓJ, neg_neg, Matrix.mul_apply]

lemma je_chr_lin_matrix (G A : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hA : A.det ≠ 0) (μ : Fin 4) :
    (Matrix.of fun r q => chrG (A * G * Aᵀ) (Dlin A D) μ q r) =
      ∑ p, A⁻¹ p μ • (A * (Matrix.of fun r q => chrG G D p q r) * A⁻¹) := by
  have hAI := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hT : Aᵀ * A⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hAI, Matrix.transpose_one]
  rw [je_chr_matrix, je_br_lin_matrix G A D hA]
  simp only [Matrix.mul_sum, Matrix.mul_smul, je_chr_matrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc Aᵀ A⁻¹ᵀ, hT, Matrix.one_mul]

lemma je_trace_similar (A X : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0) :
    (A * X * A⁻¹).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mul]

lemma je_trace_chr_lin (G A : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hA : A.det ≠ 0) (μ : Fin 4) :
    (Matrix.of fun r q => chrG (A * G * Aᵀ) (Dlin A D) μ q r).trace =
      ∑ p, A⁻¹ p μ * (Matrix.of fun r q => chrG G D p q r).trace := by
  rw [je_chr_lin_matrix G A D hA]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, je_trace_similar A _ hA]

lemma je_trace_product_lin (A : Matrix (Fin 4) (Fin 4) ℝ)
    (C : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0) (μ ν : Fin 4) :
    ((∑ p, A⁻¹ p μ • (A * C p * A⁻¹)) *
      (∑ q, A⁻¹ q ν • (A * C q * A⁻¹))).trace =
      ∑ p, ∑ q, A⁻¹ p μ * A⁻¹ q ν * (C p * C q).trace := by
  have hAI := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hp : ∀ p q, (A * C p * A⁻¹) * (A * C q * A⁻¹) = A * (C p * C q) * A⁻¹ := by
    intro p q
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A⁻¹ A, hAI, Matrix.one_mul]
  rw [Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    hp, je_trace_similar A _ hA]
  simp only [smul_eq_mul]
  ring

lemma je_PG_matrix (G : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    PG G D = ∑ μ, ∑ ν, G μ ν *
      (((Matrix.of fun r q => chrG G D μ q r) *
        (Matrix.of fun r q => chrG G D ν q r)).trace -
        ∑ α, chrG G D μ ν α * (Matrix.of fun r q => chrG G D α q r).trace) := by
  unfold PG
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.of_apply, Matrix.diag_apply,
    mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  arith_congr
  rw [Finset.sum_comm]

lemma je_trace_contract_lin (A : Matrix (Fin 4) (Fin 4) ℝ)
    (C : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0) (μ ν : Fin 4) :
    (∑ α, (∑ p, A⁻¹ p μ • (A * C p * A⁻¹)) α ν *
      (∑ r, A⁻¹ r α * (C r).trace)) =
      ∑ p, ∑ q, A⁻¹ p μ * A⁻¹ q ν * (∑ r, C p r q * (C r).trace) := by
  have hAI := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have ht : (fun α => ∑ r, A⁻¹ r α * (C r).trace) = (fun r => (C r).trace) ᵥ* A⁻¹ := by
    funext α
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hv : (fun α => ∑ r, A⁻¹ r α * (C r).trace) ᵥ*
      (∑ p, A⁻¹ p μ • (A * C p * A⁻¹)) =
      ∑ p, A⁻¹ p μ • ((fun r => (C r).trace) ᵥ* (C p * A⁻¹)) := by
    rw [ht, Matrix.vecMul_sum]
    simp only [Matrix.vecMul_smul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc A⁻¹ A, hAI, Matrix.one_mul]
  have hh := congrFun hv ν
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hh
  calc
    _ = ∑ α, (∑ r, A⁻¹ r α * (C r).trace) *
        (∑ p, A⁻¹ p μ • (A * C p * A⁻¹)) α ν := by
      exact Finset.sum_congr rfl fun α _ => mul_comm _ _
    _ = _ := hh
    _ = _ := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring

lemma je_PG_lin (G A : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hA : A.det ≠ 0) :
    PG (A * G * Aᵀ) (Dlin A D) = PG G D := by
  let C : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun p => Matrix.of fun r q => chrG G D p q r
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun p q =>
    (C p * C q).trace - ∑ r, C p r q * (C r).trace
  have hQ : ∀ μ ν,
      ((Matrix.of fun r q => chrG (A * G * Aᵀ) (Dlin A D) μ q r) *
        (Matrix.of fun r q => chrG (A * G * Aᵀ) (Dlin A D) ν q r)).trace -
        (∑ α, chrG (A * G * Aᵀ) (Dlin A D) μ ν α *
          (Matrix.of fun r q => chrG (A * G * Aᵀ) (Dlin A D) α q r).trace) =
        Einstein1916.Grundlage.cov2 A Q μ ν := by
    intro μ ν
    have hc : ∀ α, chrG (A * G * Aᵀ) (Dlin A D) μ ν α =
        (∑ p, A⁻¹ p μ • (A * C p * A⁻¹)) α ν := by
      intro α
      exact congrFun (congrFun (je_chr_lin_matrix G A D hA μ) α) ν
    simp only [je_trace_chr_lin G A D hA]
    simp only [je_chr_lin_matrix G A D hA, hc]
    rw [je_trace_product_lin A C hA, je_trace_contract_lin A C hA]
    simp only [Einstein1916.Grundlage.cov2, Q, Matrix.of_apply, C, mul_sub,
      Finset.sum_sub_distrib]
  rw [je_PG_matrix, je_PG_matrix]
  simp only [hQ]
  exact Einstein1916.Grundlage.contract_law A G Q hA

lemma je_sG_lin (G A : Matrix (Fin 4) (Fin 4) ℝ) :
    sG (A * G * Aᵀ) = sG G / |A.det| := by
  simp only [sG, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_mul,
    Matrix.det_transpose]
  have he : -(A.det * G.det * A.det)⁻¹ = -G.det⁻¹ / A.det ^ 2 := by
    simp only [_root_.mul_inv_rev, div_eq_mul_inv]
    ring
  rw [he, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs]

set_option maxHeartbeats 1600000 in
lemma je_noninvariant :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℝ) (D ddx : Fin 4 → Fin 4 → Fin 4 → ℝ) (c : ℝ),
      G.det < 0 ∧ (∀ μ ν, G μ ν = G ν μ) ∧ (∀ c μ ν, D c μ ν = D c ν μ) ∧
      (∀ s n a, ddx s n a = ddx s a n) ∧
      HasDerivAt (fun ε : ℝ => GsG 1 0 G (D + ε • dD12 G D 0 ddx) / sG G) c 0 ∧ c ≠ 0 := by
  let G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, -1, -1, 1]
  let D : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c μ ν => if c = 0 ∧ μ = 0 ∧ ν = 0 then 1 else 0
  let ddx : Fin 4 → Fin 4 → Fin 4 → ℝ := fun s n a => if s = 0 ∧ n = 1 ∧ a = 1 then 1 else 0
  let E := dD12 G D 0 ddx
  have hG : G.det < 0 := by norm_num [G, Matrix.det_diagonal, Fin.prod_univ_four]
  have hGi : G⁻¹ = G := by
    apply Matrix.inv_eq_left_inv
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> norm_num [G, Matrix.mul_apply, Fin.sum_univ_four]
  have hs : sG G = 1 := by
    rw [sG, hGi]
    norm_num [G, Matrix.det_diagonal, Fin.prod_univ_four]
  have hE : ∀ c μ ν, E c μ ν =
      if c = 1 ∧ ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) then -1 else 0 := by
    intro c μ ν
    fin_cases c <;> fin_cases μ <;> fin_cases ν <;>
      norm_num [E, dD12, G, D, ddx, Fin.sum_univ_four, Matrix.diagonal_apply]
  have hCD : ∀ μ ν α, ΓJ G D μ ν α = if μ = 0 ∧ ν = 0 ∧ α = 0 then -1 / 2 else 0 := by
    intro μ ν α
    fin_cases μ <;> fin_cases ν <;> fin_cases α <;>
      norm_num [ΓJ, Einstein1915.Nov4.brJ, Einstein1915.Nov4.dlow, hGi, G, D,
        Matrix.diagonal_apply, Fin.sum_univ_four]
  have hCE : ∀ μ ν α, ΓJ G E μ ν α = if μ = 1 ∧ ν = 1 ∧ α = 0 then 1 else 0 := by
    intro μ ν α
    fin_cases μ <;> fin_cases ν <;> fin_cases α <;>
      norm_num [ΓJ, Einstein1915.Nov4.brJ, Einstein1915.Nov4.dlow, hGi, G, hE,
        Matrix.diagonal_apply, Fin.sum_univ_four]
  refine ⟨G, D, ddx, -1 / 2, hG, ?_, ?_, ?_, ?_, by norm_num⟩
  · exact Einstein1918.Energiesatz.diag_symm _
  · intro c μ ν
    simp only [D]
    exact if_congr (by tauto) rfl rfl
  · intro s n a
    simp only [ddx]
    exact if_congr (by tauto) rfl rfl
  · have hd := Einstein1918.Energiesatz.hasDerivAt_PG_line G D E
    have hv : (∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν *
        (ΓJ G E μ α β * ΓJ G D ν β α + ΓJ G D μ α β * ΓJ G E ν β α -
          ΓJ G E μ ν α * ΓJ G D α β β - ΓJ G D μ ν α * ΓJ G E α β β)) = -1 / 2 := by
      norm_num [hCD, hCE, G, Fin.sum_univ_four, Matrix.diagonal_apply]
    rw [hv] at hd
    change HasDerivAt (fun ε : ℝ => GsG 1 0 G (fun c μ ν => D c μ ν + ε * E c μ ν) / sG G) (-1 / 2) 0
    simpa only [GsG, hs, one_div, inv_one, one_mul, mul_one, mul_zero,
      zero_div, zero_mul, add_zero, div_one] using hd

lemma je_hasDerivAt_det (A : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (H : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j, HasDerivAt (fun ε => A ε i j) (H i j) 0) :
    HasDerivAt (fun ε => (A ε).det) (∑ i, ∑ k, (A 0).adjugate i k * H k i) 0 := by
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
    fun σ _ => (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hA (σ i) i).const_mul
      (((Equiv.Perm.sign σ : ℤ) : ℝ))
  have he : (fun ε : ℝ => ∑ σ : Equiv.Perm (Fin 4),
      (((Equiv.Perm.sign σ : ℤ) : ℝ)) * ∏ i, A ε (σ i) i) = fun ε => (A ε).det := by
    funext ε
    exact (Matrix.det_apply' (A ε)).symm
  rw [he] at hd
  simp only [smul_eq_mul] at hd
  exact hd.congr_deriv (Einstein1915.Nov4.jacobi_sum (A 0) H)

lemma je_line_entry (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    HasDerivAt (fun ε : ℝ => (1 + ε • M : Matrix (Fin 4) (Fin 4) ℝ) i j) (M i j) 0 := by
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const (M i j)).const_add ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j))

lemma je_det_line (M : Matrix (Fin 4) (Fin 4) ℝ) :
    HasDerivAt (fun ε : ℝ => (1 + ε • M : Matrix (Fin 4) (Fin 4) ℝ).det) M.trace 0 := by
  have hd := je_hasDerivAt_det (fun ε : ℝ => 1 + ε • M) M (je_line_entry M)
  simpa [Matrix.trace, Matrix.one_apply, ite_mul] using hd

lemma je_inv_line (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    HasDerivAt (fun ε : ℝ => (1 + ε • M : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ i j) (-M i j) 0 := by
  let A : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun ε => 1 + ε • M
  have hd : ∀ i j, DifferentiableAt ℝ (fun ε => (A ε)⁻¹ i j) 0 :=
    Einstein1915.Nov4.differentiableAt_inv' (fun i j => (je_line_entry M i j).differentiableAt) (by simp [A])
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ), (A ε).det ≠ 0 :=
    (je_det_line M).continuousAt.eventually_ne (by simp)
  have hprod := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hd i k).hasDerivAt.mul (je_line_entry M k j)
  have heq : (fun ε => ∑ k, (A ε)⁻¹ i k * A ε k j) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) := by
    filter_upwards [he] with ε hε
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul (A ε) (isUnit_iff_ne_zero.mpr hε)) i) j
    exact h
  have hc := (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j)).congr_of_eventuallyEq heq
  have hv := hprod.unique hc
  have hv' : deriv (fun ε => (A ε)⁻¹ i j) 0 + M i j = 0 := by
    simpa [A, Finset.sum_add_distrib, Matrix.one_apply, mul_ite, ite_mul] using hv
  exact (hd i j).hasDerivAt.congr_deriv (by linarith)

lemma je_Glin_line (G M : Matrix (Fin 4) (Fin 4) ℝ) (hG : ∀ μ ν, G μ ν = G ν μ) :
    HasDerivAt (fun ε : ℝ => (1 + ε • M) * G * (1 + ε • M)ᵀ) (dG11 G M) 0 := by
  apply hasDerivAt_pi.mpr
  intro μ
  apply hasDerivAt_pi.mpr
  intro ν
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      ((je_line_entry M μ a).mul_const (G a b))).mul (je_line_entry M ν b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  convert hd using 1
  simp [dG11, Matrix.one_apply, Finset.sum_add_distrib,
    mul_ite, ite_mul, hG]
  simp only [Fin.sum_univ_four]
  ring

lemma je_Dlin_line (G M : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hD : ∀ c μ ν, D c μ ν = D c ν μ) :
    HasDerivAt (fun ε : ℝ => Dlin (1 + ε • M) D) (dD12 G D M 0) 0 := by
  apply hasDerivAt_pi.mpr
  intro c
  apply hasDerivAt_pi.mpr
  intro μ
  apply hasDerivAt_pi.mpr
  intro ν
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun e _ =>
        (((je_line_entry M μ a).mul (je_line_entry M ν b)).mul_const (D e a b)).mul (je_inv_line M e c)
  change HasDerivAt (fun ε : ℝ => ∑ a, ∑ b, ∑ e,
    (1 + ε • M : Matrix (Fin 4) (Fin 4) ℝ) μ a * (1 + ε • M) ν b * D e a b * (1 + ε • M)⁻¹ e c) _ 0
  convert hd using 1
  simp [dD12, Matrix.one_apply, Finset.sum_add_distrib, add_mul, mul_ite, ite_mul, hD]
  simp only [Fin.sum_univ_four]
  ring

lemma je_g_deriv (κ lam : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hG : G.det < 0) (μ ν : Fin 4) :
    HasDerivAt (fun ε : ℝ => GsG κ lam (G + ε • symE μ ν) D) (dFg (GsG κ lam) G D μ ν) 0 := by
  have hd := hasDerivAt_GsG_line κ lam G (symE μ ν) D 0 hG
    (symE_symm μ ν) (fun _ _ _ => rfl)
  have hd' : DifferentiableAt ℝ (fun ε : ℝ => GsG κ lam (G + ε • symE μ ν) D) 0 := by
    simpa only [smul_zero, add_zero] using hd.differentiableAt
  exact hd'.hasDerivAt

lemma je_d_deriv (κ lam : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hG : G.det < 0) (μ ν α : Fin 4) :
    HasDerivAt (fun ε : ℝ => GsG κ lam G (D + ε • symE3 α μ ν)) (dFd (GsG κ lam) G D μ ν α) 0 := by
  have hd := hasDerivAt_GsG_line κ lam G 0 D (symE3 α μ ν) hG
    (fun _ _ => rfl) (symE3_symm α μ ν)
  have hd' : DifferentiableAt ℝ (fun ε : ℝ => GsG κ lam G (D + ε • symE3 α μ ν)) 0 := by
    simpa only [smul_zero, add_zero] using hd.differentiableAt
  exact hd'.hasDerivAt

lemma je_curve_deriv (κ lam : ℝ) (G H : Matrix (Fin 4) (Fin 4) ℝ)
    (D E : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (γ : ℝ → Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → Fin 4 → Fin 4 → ℝ))
    (hG : G.det < 0) (hH : ∀ μ ν, H μ ν = H ν μ) (hE : ∀ c μ ν, E c μ ν = E c ν μ)
    (hγ : HasDerivAt γ (H, E) 0) (hγ0 : γ 0 = (G, D)) :
    HasDerivAt (fun ε => GsG κ lam (γ ε).1 (γ ε).2)
      (∑ μ, ∑ ν, dFg (GsG κ lam) G D μ ν * H μ ν +
        ∑ c, ∑ μ, ∑ ν, dFd (GsG κ lam) G D μ ν c * E c μ ν) 0 := by
  have hf' : DifferentiableAt ℝ
      (fun p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → Fin 4 → Fin 4 → ℝ) => GsG κ lam p.1 p.2) (G, D) := by
    convert! differentiableAt_GsG κ lam G D hG using 1
  have hf := hf'.hasFDerivAt
  have hl : HasDerivAt (fun ε : ℝ => (G + ε • H, D + ε • E)) (H, E) 0 := by
    simpa only [one_smul] using!
      ((((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add G).prodMk
        (((hasDerivAt_id' (0 : ℝ)).smul_const E).const_add D))
  have h1 := hf.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h2 := hasDerivAt_GsG_line κ lam G H D E hG hH hE
  have hv := h1.unique h2
  exact (hf.comp_hasDerivAt_of_eq 0 hγ hγ0.symm).congr_deriv hv

lemma je_symE_index (μ ν : Fin 4) : symE μ ν = symE ν μ := by
  ext a b
  simp only [symE, Matrix.of_apply]
  ring

lemma je_dFg_symm
    (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    dFg F G D μ ν = dFg F G D ν μ := by
  unfold dFg
  rw [je_symE_index μ ν]

lemma je_dFd_symm
    (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν c : Fin 4) :
    dFd F G D μ ν c = dFd F G D ν μ c := by
  have he : symE3 c μ ν = symE3 c ν μ := by
    funext a b d
    change (if a = c then symE μ ν b d else 0) = (if a = c then symE ν μ b d else 0)
    rw [je_symE_index μ ν]
  unfold dFd
  rw [he]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
lemma je_regroup
    (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G M : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ μ, ∑ ν, dFg F G D μ ν * dG11 G M μ ν) +
        (∑ c, ∑ μ, ∑ ν, dFd F G D μ ν c * dD12 G D M 0 c μ ν) + F G D * M.trace =
      ∑ σ, ∑ ν, S14 F G D ν σ * M σ ν := by
  simp [dG11, dD12, S14, Matrix.trace, Matrix.diag_apply, dl, Fin.sum_univ_four]
  simp only [je_dFg_symm F G D, je_dFd_symm F G D]
  ring

lemma je_Dlin_one (D : Fin 4 → Fin 4 → Fin 4 → ℝ) : Dlin 1 D = D := by
  funext c μ ν
  simp [Dlin, Matrix.one_apply, mul_ite, ite_mul]

lemma je_GsG_lin (κ lam : ℝ) (G A : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hκ : κ ≠ 0) (hA : A.det ≠ 0) :
    GsG κ lam (A * G * Aᵀ) (Dlin A D) * |A.det| = GsG κ lam G D := by
  simp only [GsG, je_sG_lin, je_PG_lin G A D hA]
  field_simp

set_option maxHeartbeats 1000000 in
lemma je_S14_zero (κ lam : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hκ : κ ≠ 0) (hG : G.det < 0)
    (hGs : ∀ μ ν, G μ ν = G ν μ) (hD : ∀ c μ ν, D c μ ν = D c ν μ) :
    ∀ ν σ, S14 (GsG κ lam) G D ν σ = 0 := by
  have hall : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
      ∑ σ, ∑ ν, S14 (GsG κ lam) G D ν σ * M σ ν = 0 := by
    intro M
    have hH : ∀ μ ν, dG11 G M μ ν = dG11 G M ν μ := by
      intro μ ν
      simp only [dG11, Matrix.of_apply]
      exact Finset.sum_congr rfl fun a _ => add_comm _ _
    have hE : ∀ c μ ν, dD12 G D M 0 c μ ν = dD12 G D M 0 c ν μ := by
      intro c μ ν
      simp only [dD12, Pi.zero_apply, mul_zero, add_zero, Fin.sum_univ_four, hD]
      ring
    have hγ := (je_Glin_line G M hGs).prodMk (je_Dlin_line G M D hD)
    have hd := je_curve_deriv κ lam G (dG11 G M) D (dD12 G D M 0)
      (fun ε => ((1 + ε • M) * G * (1 + ε • M)ᵀ, Dlin (1 + ε • M) D))
      hG hH hE hγ (by simp [je_Dlin_one])
    have ha : HasDerivAt (fun ε : ℝ => |(1 + ε • M : Matrix (Fin 4) (Fin 4) ℝ).det|) M.trace 0 := by
      refine (je_det_line M).congr_of_eventuallyEq ?_
      filter_upwards [(je_det_line M).continuousAt.eventually
        (lt_mem_nhds (by simp : (0 : ℝ) < (1 + (0 : ℝ) • M).det))] with ε hε using abs_of_pos hε
    have hw := hd.fun_mul ha
    have he : (fun ε : ℝ => GsG κ lam ((1 + ε • M) * G * (1 + ε • M)ᵀ)
        (Dlin (1 + ε • M) D) * |(1 + ε • M).det|) =ᶠ[𝓝 0] (fun _ => GsG κ lam G D) := by
      have hedet : ∀ᶠ ε in 𝓝 (0 : ℝ), (1 + ε • M : Matrix (Fin 4) (Fin 4) ℝ).det ≠ 0 :=
        (je_det_line M).continuousAt.eventually_ne (by simp)
      filter_upwards [hedet] with ε hε
      exact je_GsG_lin κ lam G (1 + ε • M) D hκ hε
    have hc := (hasDerivAt_const (0 : ℝ) (GsG κ lam G D)).congr_of_eventuallyEq he
    have hv := hw.unique hc
    have hv' : (∑ μ, ∑ ν, dFg (GsG κ lam) G D μ ν * dG11 G M μ ν) +
        (∑ c, ∑ μ, ∑ ν, dFd (GsG κ lam) G D μ ν c * dD12 G D M 0 c μ ν) +
        GsG κ lam G D * M.trace = 0 := by
      simpa only [zero_smul, add_zero, Matrix.one_mul, Matrix.transpose_one,
        Matrix.mul_one, Matrix.det_one, abs_one, mul_one, je_Dlin_one, Matrix.of_apply] using hv
    rw [je_regroup] at hv'
    exact hv'
  intro ν σ
  have h := hall (Matrix.of fun i j => if i = σ then if j = ν then 1 else 0 else 0)
  simpa [Matrix.of_apply, mul_ite] using h

/-- (15), p. 1114, and the two claims before it. -/
theorem eq15 : Eq15 := by
  refine ⟨?_, ?_, je_noninvariant⟩
  · intro κ lam G D hκ hG hGs hD
    exact ⟨je_g_deriv κ lam G D hG, je_d_deriv κ lam G D hG,
      je_S14_zero κ lam G D hκ hG hGs hD⟩
  · intro G D A hG hGs hA
    exact ⟨je_PG_lin G A D hA, je_sG_lin G A⟩

end PartE

/-! ## A: (2) and (3) -/

section PartA

lemma ja_contDiff_entry {n : WithTop ℕ∞} {Gu : Pt → Fin 4 → Fin 4 → ℝ}
    (hGu : ContDiff ℝ n Gu) (μ ν : Fin 4) : ContDiff ℝ n (fun x => Gu x μ ν) :=
  contDiff_pi.mp (contDiff_pi.mp hGu μ) ν

lemma ja_contDiff_coeff
    {a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (ha : ContDiff ℝ 1 a) (σ τ μ ν : Fin 4) :
    ContDiff ℝ 1 (fun G => a G σ τ μ ν) :=
  contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp ha σ) τ) μ) ν

lemma ja_contDiff_pd {f : Pt → ℝ} (hf : ContDiff ℝ 2 f) (c : Fin 4) :
    ContDiff ℝ 1 (pd f c) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma ja_fderiv_jet1 {Gu : Pt → Fin 4 → Fin 4 → ℝ} (hGu : ContDiff ℝ 2 Gu)
    (x : Pt) (c : Fin 4) : fderiv ℝ Gu x (Pi.single c 1) = jet1 Gu x c := by
  have hd := hGu.differentiable two_ne_zero x
  ext μ ν
  change _ = fderiv ℝ (fun z => Gu z μ ν) x (Pi.single c 1)
  rw [fderiv_apply (differentiableAt_pi.mp hd μ) ν, fderiv_apply hd μ]
  rfl

lemma ja_contDiff_Wdiv
    {a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {Gu : Pt → Fin 4 → Fin 4 → ℝ} (ha : ContDiff ℝ 1 a) (hGu : ContDiff ℝ 2 Gu)
    (σ : Fin 4) : ContDiff ℝ 1 (Wdiv a Gu σ) := by
  unfold Wdiv
  exact ContDiff.sum fun τ _ => ContDiff.sum fun μ _ => ContDiff.sum fun ν _ =>
    ((ja_contDiff_coeff ha σ τ μ ν).comp (hGu.of_le (by norm_num))).mul
      (ja_contDiff_pd (ja_contDiff_entry hGu μ ν) τ)

lemma ja_pd_Wdiv
    (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Gu : Pt → Fin 4 → Fin 4 → ℝ) (ha : ContDiff ℝ 1 a) (hGu : ContDiff ℝ 2 Gu)
    (σ c : Fin 4) (x : Pt) :
    pd (Wdiv a Gu σ) c x = ∑ τ, ∑ μ, ∑ ν,
      (fderiv ℝ (fun G => a G σ τ μ ν) (Gu x) (jet1 Gu x c) * jet1 Gu x τ μ ν
        + a (Gu x) σ τ μ ν * pd2 (fun z => Gu z μ ν) τ c x) := by
  have hterm : ∀ τ μ ν, DifferentiableAt ℝ
      (fun z => a (Gu z) σ τ μ ν * pd (fun y => Gu y μ ν) τ z) x := by
    intro τ μ ν
    exact (((ja_contDiff_coeff ha σ τ μ ν).comp
      (hGu.of_le (by norm_num))).differentiable one_ne_zero x).mul
        ((ja_contDiff_pd (ja_contDiff_entry hGu μ ν) τ).differentiable one_ne_zero x)
  unfold Wdiv
  rw [Einstein1915.Nov4.pd_sum (fun τ => DifferentiableAt.fun_sum fun μ _ =>
    DifferentiableAt.fun_sum fun ν _ => hterm τ μ ν)]
  refine sum_congr rfl fun τ _ => ?_
  rw [Einstein1915.Nov4.pd_sum (fun μ => DifferentiableAt.fun_sum fun ν _ => hterm τ μ ν)]
  refine sum_congr rfl fun μ _ => ?_
  rw [Einstein1915.Nov4.pd_sum (hterm τ μ)]
  refine sum_congr rfl fun ν _ => ?_
  have hA := (ja_contDiff_coeff ha σ τ μ ν).differentiable one_ne_zero
  have hG := hGu.differentiable two_ne_zero
  have hchain : pd (fun z => a (Gu z) σ τ μ ν) c x =
      fderiv ℝ (fun G => a G σ τ μ ν) (Gu x) (jet1 Gu x c) := by
    unfold pd
    rw [fderiv_fun_comp x (hA (Gu x)) (hG x), ContinuousLinearMap.comp_apply,
      ja_fderiv_jet1 hGu]
  have hAx : DifferentiableAt ℝ (fun z => a (Gu z) σ τ μ ν) x := (hA (Gu x)).comp x (hG x)
  rw [Einstein1915.Nov4.pd_mul hAx
    ((ja_contDiff_pd (ja_contDiff_entry hGu μ ν) τ).differentiable one_ne_zero x), hchain]
  change a (Gu x) σ τ μ ν * pd2 (fun z => Gu z μ ν) τ c x +
    jet1 Gu x τ μ ν * fderiv ℝ (fun G => a G σ τ μ ν) (Gu x) (jet1 Gu x c) = _
  ring

lemma ja_eq2_pointwise
    (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Gu : Pt → Fin 4 → Fin 4 → ℝ) (x : Pt) (ha : ContDiff ℝ 1 a) (hGu : ContDiff ℝ 2 Gu) :
    h2nd a Gu x = h1st a (Gu x) (jet1 Gu x) + ∑ σ, pd (Wdiv a Gu σ) σ x := by
  have hdiv : ∑ σ, pd (Wdiv a Gu σ) σ x =
      -h1st a (Gu x) (jet1 Gu x) + h2nd a Gu x := by
    calc
      ∑ σ, pd (Wdiv a Gu σ) σ x = ∑ σ, ∑ τ, ∑ μ, ∑ ν,
          (fderiv ℝ (fun G => a G σ τ μ ν) (Gu x) (jet1 Gu x σ) * jet1 Gu x τ μ ν
            + a (Gu x) σ τ μ ν * pd2 (fun z => Gu z μ ν) σ τ x) := by
        refine sum_congr rfl fun σ _ => ?_
        rw [ja_pd_Wdiv a Gu ha hGu]
        refine sum_congr rfl fun τ _ => sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
        rw [Einstein1915.Nov4.pd2_comm (ja_contDiff_entry hGu μ ν).contDiffAt τ σ]
      _ = _ := by simp only [h1st, h2nd, sum_add_distrib, neg_neg]
  linear_combination -hdiv

lemma ja_Wdiv_eq_of_eventuallyEq
    (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    {Gu Gv : Pt → Fin 4 → Fin 4 → ℝ} {x : Pt} (heq : Gu =ᶠ[𝓝 x] Gv) (σ : Fin 4) :
    Wdiv a Gu σ x = Wdiv a Gv σ x := by
  unfold Wdiv
  refine sum_congr rfl fun τ _ => sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
  rw [heq.self_of_nhds]
  arith_congr
  exact Einstein1915.Nov4.pd_eq_of_eventuallyEq
    (heq.mono fun z hz => congrArg (fun G => G μ ν) hz) τ

lemma ja_tsupport_Wdiv_sub
    (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Gu h : Pt → Fin 4 → Fin 4 → ℝ) (ε : ℝ) (σ : Fin 4) :
    tsupport (Wdiv a (Gu + ε • h) σ - Wdiv a Gu σ) ⊆ tsupport h := by
  apply closure_minimal _ (isClosed_tsupport h)
  refine Function.support_subset_iff'.mpr fun x hx => ?_
  have heq : Gu + ε • h =ᶠ[𝓝 x] Gu := by
    filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hx] with z hz
    change Gu z + ε • h z = Gu z
    rw [image_eq_zero_of_notMem_tsupport hz, smul_zero, add_zero]
  exact sub_eq_zero.mpr (ja_Wdiv_eq_of_eventuallyEq a heq σ)

lemma ja_continuous_pd {f : Pt → ℝ} (hf : ContDiff ℝ 1 f) (c : Fin 4) :
    Continuous (pd f c) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma ja_integrableOn_pd {f : Pt → ℝ} (hf : ContDiff ℝ 1 f) (c : Fin 4)
    {Ω : Set Pt} (hΩ : Bornology.IsBounded Ω) : IntegrableOn (pd f c) Ω :=
  ((ja_continuous_pd hf c).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
    subset_closure

lemma ja_integral_pd_eq_zero {f : Pt → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (c : Fin 4) : ∫ x, pd f c x = 0 := by
  have hi : Integrable (pd f c) :=
    (ja_continuous_pd hf c).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (Pi.single c 1))
  change Integrable (fun x : Pt => fderiv ℝ f x (Pi.single c (1 : ℝ))) volume at hi
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Pt => (1 : ℝ)) (g := f) (v := Pi.single c 1)
    (by simp) (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa [pd] using h

/-- (2) and (3), p. 1112. -/
theorem eq2 : Eq2 := by
  refine ⟨ja_eq2_pointwise, ?_⟩
  intro a Gu h Ω ha hGu hh hhc hΩ hb hs ε
  have hGuε : ContDiff ℝ 2 (Gu + ε • h) := hGu.add (hh.const_smul ε)
  have hW := ja_contDiff_Wdiv ha hGu
  have hWε := ja_contDiff_Wdiv ha hGuε
  have hi : ∀ σ, IntegrableOn (pd (Wdiv a Gu σ) σ) Ω :=
    fun σ => ja_integrableOn_pd (hW σ) σ hb
  have hiε : ∀ σ, IntegrableOn (pd (Wdiv a (Gu + ε • h) σ) σ) Ω :=
    fun σ => ja_integrableOn_pd (hWε σ) σ hb
  have hsame : ∀ σ, (∫ x in Ω, pd (Wdiv a (Gu + ε • h) σ) σ x) =
      ∫ x in Ω, pd (Wdiv a Gu σ) σ x := by
    intro σ
    let V := Wdiv a (Gu + ε • h) σ - Wdiv a Gu σ
    have hV : ContDiff ℝ 1 V := (hWε σ).sub (hW σ)
    have hVs : tsupport V ⊆ tsupport h := ja_tsupport_Wdiv_sub a Gu h ε σ
    have hVc : HasCompactSupport V :=
      hhc.isCompact.of_isClosed_subset (isClosed_tsupport V) hVs
    have hzero : (∫ x in Ω, pd V σ x) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ja_integral_pd_eq_zero hV hVc]
      intro x hx
      apply image_eq_zero_of_notMem_tsupport
      intro hxp
      exact hx (hs (hVs (tsupport_fderiv_apply_subset ℝ (Pi.single σ 1) hxp)))
    have heq : pd V σ = fun x => pd (Wdiv a (Gu + ε • h) σ) σ x - pd (Wdiv a Gu σ) σ x := by
      funext x
      exact Einstein1915.Nov4.pd_sub ((hWε σ).differentiable one_ne_zero x)
        ((hW σ).differentiable one_ne_zero x) σ
    rw [heq, integral_sub (hiε σ) (hi σ)] at hzero
    exact sub_eq_zero.mp hzero
  have hsplit : ∀ (G : Pt → Fin 4 → Fin 4 → ℝ), ContDiff ℝ 2 G →
      (fun x => h2nd a G x - h1st a (G x) (jet1 G x)) = fun x => ∑ σ, pd (Wdiv a G σ) σ x := by
    intro G hG
    funext x
    linear_combination ja_eq2_pointwise a G x ha hG
  rw [hsplit _ hGuε, hsplit _ hGu]
  refine ⟨integrable_finsetSum _ (fun σ _ => hiε σ), ?_⟩
  rw [integral_finsetSum _ (fun σ _ => hiε σ), integral_finsetSum _ (fun σ _ => hi σ)]
  exact sum_congr rfl fun σ _ => hsame σ

end PartA

/-! ## C: (11) and (12) -/

section PartC

open Einstein1915.Nov4 (pd_const pd_add pd_mul pd_const_mul pd_sum pd_eq_of_eventuallyEq
  differentiableAt_pd)

lemma jc_jac_zero (ξ : Fin 4 → Pt → ℝ) (x : Pt) : jacE ξ 0 x = 1 := by
  ext i j
  simp [jacE, Matrix.one_apply]

lemma jc_jac_deriv (ξ : Fin 4 → Pt → ℝ) (x : Pt) (i j : Fin 4) :
    HasDerivAt (fun ε => jacE ξ ε x i j) (pd (ξ i) j x) 0 := by
  simpa [jacE] using
    ((hasDerivAt_id' (0 : ℝ)).mul_const (pd (ξ i) j x)).const_add
      (if i = j then 1 else 0)

lemma jc_jac_inv_deriv (ξ : Fin 4 → Pt → ℝ) (x : Pt) (i j : Fin 4) :
    HasDerivAt (fun ε => (jacE ξ ε x)⁻¹ i j) (-pd (ξ i) j x) 0 := by
  have hd : (jacE ξ 0 x).det ≠ 0 := by simp [jc_jac_zero]
  have hJ := fun i j => (jc_jac_deriv ξ x i j).differentiableAt
  have hi := (Einstein1916.Grundlage.differentiableAt_inv4 hJ hd i j).hasDerivAt
  have hv := Einstein1916.Grundlage.fderiv_inv_apply hJ hd (1 : ℝ) i j
  simp only [fderiv_apply_one_eq_deriv, (jc_jac_deriv ξ x _ _).deriv,
    jc_jac_zero, inv_one, Matrix.one_apply] at hv
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hv
  rwa [hv] at hi

lemma jc_phi_diff (ξ : Fin 4 → Pt → ℝ) (ε : ℝ) (x : Pt)
    (hξ : ∀ s, DifferentiableAt ℝ (ξ s) x) : DifferentiableAt ℝ (phiE ξ ε) x := by
  apply differentiableAt_pi.mpr
  intro i
  exact (differentiableAt_apply i x).add ((hξ i).const_mul ε)

lemma jc_pd_phi (ξ : Fin 4 → Pt → ℝ) (ε : ℝ) (x : Pt)
    (hξ : ∀ s, DifferentiableAt ℝ (ξ s) x) (s c : Fin 4) :
    pd (fun z => phiE ξ ε z s) c x = jacE ξ ε x s c := by
  unfold phiE jacE
  rw [pd_add (differentiableAt_apply s x) ((hξ s).const_mul ε),
    pd_const_mul (hξ s)]
  simp [pd, fderiv_apply, Pi.single_apply]

lemma jc_pd_comp (f : Pt → ℝ) (φ : Pt → Pt) (x : Pt)
    (hf : DifferentiableAt ℝ f (φ x)) (hφ : DifferentiableAt ℝ φ x) (c : Fin 4) :
    pd (fun z => f (φ z)) c x =
      ∑ s, pd f s (φ x) * pd (fun z => φ z s) c x := by
  rw [pd, fderiv_fun_comp x hf hφ, ContinuousLinearMap.comp_apply,
    Einstein1916.Grundlage.fderiv_apply_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hs := ((hasFDerivAt_apply s (φ x)).comp x hφ.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => φ z s) x = _ at hs
  simp only [pd]
  rw [hs]
  simp [mul_comm]

lemma jc_jac_diff (ξ : Fin 4 → Pt → ℝ) (ε : ℝ) (x : Pt)
    (hξ : ∀ s, ContDiff ℝ 2 (ξ s)) (i j : Fin 4) :
    DifferentiableAt ℝ (fun z => jacE ξ ε z i j) x := by
  exact (differentiableAt_pd (hξ i).contDiffAt j).const_mul ε |>.const_add _

lemma jc_pd_jac (ξ : Fin 4 → Pt → ℝ) (ε : ℝ) (x : Pt)
    (hξ : ∀ s, ContDiff ℝ 2 (ξ s)) (i j c : Fin 4) :
    pd (fun z => jacE ξ ε z i j) c x = ε * pd2 (ξ i) j c x := by
  change pd (fun z => (if i = j then 1 else 0) + ε * pd (ξ i) j z) c x = _
  rw [pd_add (differentiableAt_const _)
    ((differentiableAt_pd (hξ i).contDiffAt j).const_mul ε), pd_const,
    pd_const_mul (differentiableAt_pd (hξ i).contDiffAt j), zero_add]
  rfl

lemma jc_tensor_entry (J G : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    (J * G * Jᵀ) μ ν = ∑ a, ∑ b, J μ a * G a b * J ν b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma jc_tensor_deriv (ξ : Fin 4 → Pt → ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (x : Pt) (hs : ∀ a b, G a b = G b a) (μ ν : Fin 4) :
    HasDerivAt (fun ε => (jacE ξ ε x * G * (jacE ξ ε x)ᵀ) μ ν)
      (dG11 G (dxF ξ x) μ ν) 0 := by
  simp_rw [jc_tensor_entry]
  have h := HasDerivAt.fun_sum (u := univ) fun a _ =>
    HasDerivAt.fun_sum (u := univ) fun b _ =>
      ((jc_jac_deriv ξ x μ a).mul_const (G a b)).mul (jc_jac_deriv ξ x ν b)
  convert h using 1
  simp only [jc_jac_zero, Matrix.one_apply, mul_ite, ite_mul, mul_one,
    one_mul, mul_zero, zero_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [dG11, dxF, Matrix.of_apply, Finset.sum_add_distrib]
  rw [add_comm]
  arith_congr
  apply Finset.sum_congr rfl
  intro a _
  rw [hs a ν, mul_comm]

lemma jc_pd_tensor (ξ : Fin 4 → Pt → ℝ) (Gu : Pt → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Pt) (hξ : ∀ s, ContDiff ℝ 2 (ξ s))
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => Gu z a b) x) (ε : ℝ) (c μ ν : Fin 4) :
    pd (fun z => (jacE ξ ε z * Gu z * (jacE ξ ε z)ᵀ) μ ν) c x =
      ∑ a, ∑ b, (jacE ξ ε x μ a * Gu x a b * (ε * pd2 (ξ ν) b c x) +
        jacE ξ ε x ν b * (jacE ξ ε x μ a * jetU Gu x c a b +
          Gu x a b * (ε * pd2 (ξ μ) a c x))) := by
  simp_rw [jc_tensor_entry]
  have hJ := jc_jac_diff ξ ε x hξ
  rw [pd_sum (F := fun a z => ∑ b, jacE ξ ε z μ a * Gu z a b * jacE ξ ε z ν b)
    (fun a => DifferentiableAt.fun_sum (u := univ) fun b _ =>
    ((hJ μ a).mul (hG a b)).mul (hJ ν b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [pd_sum (F := fun b z => jacE ξ ε z μ a * Gu z a b * jacE ξ ε z ν b)
    (fun b => ((hJ μ a).mul (hG a b)).mul (hJ ν b))]
  apply Finset.sum_congr rfl
  intro b _
  rw [pd_mul (f := fun z => jacE ξ ε z μ a * Gu z a b)
      (h := fun z => jacE ξ ε z ν b) ((hJ μ a).mul (hG a b)) (hJ ν b),
    pd_mul (f := fun z => jacE ξ ε z μ a) (h := fun z => Gu z a b) (hJ μ a) (hG a b),
    jc_pd_jac ξ ε x hξ, jc_pd_jac ξ ε x hξ]
  rfl

lemma jc_pd_tensor_zero (ξ : Fin 4 → Pt → ℝ) (Gu : Pt → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Pt) (c μ ν : Fin 4) :
    pd (fun z => (jacE ξ 0 z * Gu z * (jacE ξ 0 z)ᵀ) μ ν) c x = jetU Gu x c μ ν := by
  simp only [jc_jac_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  rfl

lemma jc_jet_symm (Gu : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hs : ∀ z a b, Gu z a b = Gu z b a) (c a b : Fin 4) :
    jetU Gu x c a b = jetU Gu x c b a := by
  unfold jetU
  arith_congr
  funext z
  exact hs z a b

lemma jc_pd_tensor_deriv (ξ : Fin 4 → Pt → ℝ) (Gu : Pt → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Pt) (hξ : ∀ s, ContDiff ℝ 2 (ξ s))
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => Gu z a b) x)
    (hs : ∀ z a b, Gu z a b = Gu z b a) (c μ ν : Fin 4) :
    HasDerivAt (fun ε => pd (fun z =>
      (jacE ξ ε z * Gu z * (jacE ξ ε z)ᵀ) μ ν) c x)
      (∑ a, (jetU Gu x c μ a * dxF ξ x ν a + Gu x μ a * ddxF ξ x ν a c +
        jetU Gu x c ν a * dxF ξ x μ a + Gu x ν a * ddxF ξ x μ a c)) 0 := by
  simp_rw [jc_pd_tensor ξ Gu x hξ hG]
  have he := fun s a => (hasDerivAt_id' (0 : ℝ)).mul_const (pd2 (ξ s) a c x)
  have h := HasDerivAt.fun_sum (u := univ) fun a _ =>
    HasDerivAt.fun_sum (u := univ) fun b _ =>
      (((jc_jac_deriv ξ x μ a).mul_const (Gu x a b)).mul (he ν b)).add
        ((jc_jac_deriv ξ x ν b).mul
          (((jc_jac_deriv ξ x μ a).mul_const (jetU Gu x c a b)).add
            ((he μ a).const_mul (Gu x a b))))
  convert h using 1
  simp only [Pi.add_apply, jc_jac_zero, Matrix.one_apply, zero_mul, mul_zero, add_zero, zero_add,
    one_mul, mul_ite, ite_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [dxF, ddxF, Matrix.of_apply]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [hs x a ν, jc_jet_symm Gu x hs c a ν]
  ring

lemma jc_row_solve (p F : Fin 4 → ℝ) (J : Matrix (Fin 4) (Fin 4) ℝ)
    (hJ : J.det ≠ 0) (h : ∀ c, ∑ s, p s * J s c = F c) (σ : Fin 4) :
    p σ = ∑ c, F c * J⁻¹ c σ := by
  have hh : p ᵥ* J = F := funext h
  have hi : (p ᵥ* J) ᵥ* J⁻¹ = p := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ),
      Matrix.vecMul_one]
  rw [hh] at hi
  exact (congrFun hi σ).symm

lemma jc_pd_xi0 (s a : Fin 4) (y : Pt) :
    pd (xi0 s) a y = if s = 0 ∧ a = 1 then 2 * y 1 else 0 := by
  change pd (fun z : Pt => if s = 0 then z 1 ^ 2 else 0) a y = _
  by_cases hs : s = 0
  · subst s
    simp only [ite_true, true_and]
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y 1) (y 1) := by
      simpa using (hasDerivAt_id' (y 1)).fun_pow 2
    exact Einstein1918.Energiesatz.pd_coordfun (i := 1) h a
  · simp [hs, pd_const]

lemma jc_jac_xi0_phi (ε : ℝ) (z : Pt) :
    jacE xi0 ε (phiE xi0 ε z) = jacE xi0 ε z := by
  ext i j
  simp only [jacE, Matrix.of_apply, jc_pd_xi0]
  simp [phiE, xi0]

lemma jc_jac_xi0_diff (ε : ℝ) (x : Pt) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y => jacE xi0 ε y i j) x := by
  simp only [jacE, Matrix.of_apply, jc_pd_xi0]
  split_ifs <;> fun_prop

/-- (11) and (12), p. 1114. -/
theorem eq11_12 : Eq11_12 := by
  constructor
  · intro ξ Gu Gp x hξ hGu hs hlaw hdiff μ ν σ
    have hG : ∀ a b, DifferentiableAt ℝ (fun z => Gu z a b) x :=
      fun a b => (hGu a b).differentiable (by norm_num) x
    have hξd : ∀ s, DifferentiableAt ℝ (ξ s) x :=
      fun s => (hξ s).differentiable (by norm_num) x
    constructor
    · apply (jc_tensor_deriv ξ (Gu x) x (hs x) μ ν).congr_of_eventuallyEq
      filter_upwards [hlaw] with ε hε
      exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ ν) hε.self_of_nhds
    · let F : ℝ → Fin 4 → ℝ := fun ε c =>
        pd (fun z => (jacE ξ ε z * Gu z * (jacE ξ ε z)ᵀ) μ ν) c x
      have hdet : ∀ᶠ ε in 𝓝 (0 : ℝ), (jacE ξ ε x).det ≠ 0 :=
        (Einstein1916.Grundlage.differentiableAt_det
          (fun i j => (jc_jac_deriv ξ x i j).differentiableAt)).continuousAt.eventually_ne
            (by simp [jc_jac_zero])
      have heq : (fun ε => pd (fun y => Gp ε y μ ν) σ (phiE ξ ε x))
          =ᶠ[𝓝 (0 : ℝ)] (fun ε => ∑ c, F ε c * (jacE ξ ε x)⁻¹ c σ) := by
        filter_upwards [hlaw, hdiff, hdet] with ε hε hd hj
        refine jc_row_solve (fun s => pd (fun y => Gp ε y μ ν) s (phiE ξ ε x))
          (F ε) (jacE ξ ε x) hj ?_ σ
        intro c
        have he : (fun z => Gp ε (phiE ξ ε z) μ ν) =ᶠ[𝓝 x]
            (fun z => (jacE ξ ε z * Gu z * (jacE ξ ε z)ᵀ) μ ν) := by
          filter_upwards [hε] with z hz
          exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ ν) hz
        have hc := pd_eq_of_eventuallyEq he c
        rw [jc_pd_comp _ _ x (hd μ ν) (jc_phi_diff ξ ε x hξd)] at hc
        simpa only [jc_pd_phi ξ ε x hξd] using hc
      have hh := HasDerivAt.fun_sum (u := univ) fun c _ =>
        (jc_pd_tensor_deriv ξ Gu x hξ hG hs c μ ν).mul (jc_jac_inv_deriv ξ x c σ)
      have hh' : HasDerivAt (fun ε => ∑ c, F ε c * (jacE ξ ε x)⁻¹ c σ)
          (dD12 (Gu x) (jetU Gu x) (dxF ξ x) (ddxF ξ x) σ μ ν) 0 := by
        convert hh using 1
        simp only [jc_pd_tensor_zero]
        simp only [jc_jac_zero, inv_one, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_neg, Finset.sum_neg_distrib]
        simp only [dD12, dxF, Matrix.of_apply, sub_eq_add_neg, Finset.sum_add_distrib]
      exact hh'.congr_of_eventuallyEq heq
  · refine ⟨fun ε y => jacE xi0 ε y * gFlatUp y * (jacE xi0 ε y)ᵀ, ?_, ?_⟩
    · intro ε z
      change jacE xi0 ε (phiE xi0 ε z) * gFlatUp (phiE xi0 ε z) *
        (jacE xi0 ε (phiE xi0 ε z))ᵀ = _
      rw [jc_jac_xi0_phi]
      rfl
    · intro ε x μ ν
      simp_rw [jc_tensor_entry]
      exact DifferentiableAt.fun_sum (u := univ) fun a _ =>
        DifferentiableAt.fun_sum (u := univ) fun b _ =>
          ((jc_jac_xi0_diff ε x μ a).mul (differentiableAt_const _)).mul
            (jc_jac_xi0_diff ε x ν b)

end PartC

end Einstein1916.Hamilton
