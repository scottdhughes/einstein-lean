import EinsteinFormal.Nov1915.Proofs3
import EinsteinFormal.Nov1915.Statements4

/-!
# Proofs of the statements of the 25 November 1915 paper

Proves `EinsteinFormal.Nov1915.Statements4` with the calculus layer of the 4 November legs.

The energy law `Div2a` is the contracted Bianchi identity. Its algebra is done at one point, on
arrays that stand for the jets there:
* `K a b c` for {ab, c} (symmetric in a, b), `P a b c d` for ∂{ab, c}/∂x_d and `Q a b c d e` for
  ∂²{ab, c}/∂x_d∂x_e (symmetric in d, e);
* `jRm K P i k l m` is {ik, lm} by the first (13), `jG` its contraction (12);
* `H a b` for g^{ab}, and `cdH K H a b c` = −Σ_r ({cr, a} g^{rb} + {cr, b} g^{ar}) for ∂g^{ab}/∂x_c.
The second Bianchi identity, contracted once (`bianchi_jet`), is one `ring` once the arrays are
written so that `ring` sees their symmetries (`bianchi_sym`). Contracting it with g^{is}
(`contract_alg`) and lowering the divergence (`div_alg`) are `ring` with no symmetry at all. The
symmetries of (ik, lm) that turn the contraction into G^k_m and make G_im symmetric are again `ring`
on symmetrized arrays (`riem_swap_alg`, `riem_pair_alg`).
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Filter Topology Finset

/-! ## The contracted Bianchi identity at a jet -/

section Bianchi

variable (K : Fin 4 → Fin 4 → Fin 4 → ℝ) (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
  (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)

/-- {ik, lm} = ∂{il, k}/∂x_m − ∂{im, k}/∂x_l + Σ_r ({il, r}{rm, k} − {im, r}{rl, k}) at the jet. -/
noncomputable def jRm (i k l m : Fin 4) : ℝ :=
  P i l k m - P i m k l + ∑ r, (K i l r * K r m k - K i m r * K r l k)

/-- ∂{ik, lm}/∂x_s at the jet, by the product rule. -/
noncomputable def jdRm (i k l m s : Fin 4) : ℝ :=
  Q i l k m s - Q i m k l s + ∑ r, (P i l r s * K r m k + K i l r * P r m k s
    - P i m r s * K r l k - K i m r * P r l k s)

/-- G_im = Σ_l {il, lm} at the jet. -/
noncomputable def jG (i m : Fin 4) : ℝ := ∑ l, jRm K P i l l m

/-- ∂G_im/∂x_s at the jet. -/
noncomputable def jdG (i m s : Fin 4) : ℝ := ∑ l, jdRm K P Q i l l m s

end Bianchi

section Contraction

variable (K : Fin 4 → Fin 4 → Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)

/-- The covariant derivative of a covariant 2-tensor (G, ∂G) along x_s:
∂G_im/∂x_s − Σ_t ({si, t} G_tm + {sm, t} G_it). -/
noncomputable def cG (G : Fin 4 → Fin 4 → ℝ) (dG : Fin 4 → Fin 4 → Fin 4 → ℝ) (i m s : Fin 4) : ℝ :=
  dG i m s - ∑ t, (K s i t * G t m + K s m t * G i t)

/-- The covariant derivative of {ik, lm} (upper index k) along x_s. -/
noncomputable def cRm (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dRm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i k l m s : Fin 4) : ℝ :=
  dRm i k l m s + ∑ t, K s t k * Rm i t l m
    - ∑ t, (K s i t * Rm t k l m + K s l t * Rm i k t m + K s m t * Rm i k l t)

/-- The second Bianchi identity contracted over k: ∇_s G_im − ∇_m G_is + Σ_k ∇_k {ik, ms}. -/
noncomputable def bianchi (G : Fin 4 → Fin 4 → ℝ) (dG : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (dRm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i m s : Fin 4) : ℝ :=
  cG K G dG i m s - cG K G dG i s m + ∑ k, cRm K Rm dRm i k m s k

/-- ∂g^{ab}/∂x_c from the compatibility of {}, g^{ab}: −Σ_r ({cr, a} g^{rb} + {cr, b} g^{ar}). -/
noncomputable def cdH (a b c : Fin 4) : ℝ := -∑ r, (K c r a * H r b + K c r b * H a r)

/-- The divergence Σ_k ∇_k Y^k_m of a mixed tensor (Y, ∂Y), upper index first. -/
noncomputable def cN (Y : Fin 4 → Fin 4 → ℝ) (dY : Fin 4 → Fin 4 → Fin 4 → ℝ) (m : Fin 4) : ℝ :=
  ∑ k, dY k m k + ∑ k, ∑ t, (K k t k * Y t m - K k m t * Y k t)

end Contraction

set_option maxHeartbeats 40000000 in
/-- The contracted second Bianchi identity, for arrays written symmetric. -/
theorem bianchi_sym (k : Fin 4 → Fin 4 → Fin 4 → ℝ) (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i m s : Fin 4) :
    let K := fun a b c => k a b c + k b a c
    let Q := fun a b c d e => q a b c d e + q a b c e d
    bianchi K (jG K P) (jdG K P Q) (jRm K P) (jdRm K P Q) i m s = 0 := by
  intro K Q
  simp only [K, Q, bianchi, cG, cRm, jdG, jG, jdRm, jRm, Fin.sum_univ_four]
  ring

/-- The contracted second Bianchi identity at a jet: K symmetric in its first pair, Q in its last. -/
theorem bianchi_jet {K : Fin 4 → Fin 4 → Fin 4 → ℝ} (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    {Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hK : ∀ a b, K a b = K b a)
    (hQ : ∀ a b c d e, Q a b c d e = Q a b c e d) (i m s : Fin 4) :
    bianchi K (jG K P) (jdG K P Q) (jRm K P) (jdRm K P Q) i m s = 0 := by
  have eK : K = fun a b c => (fun a b c => K a b c / 2) a b c + (fun a b c => K a b c / 2) b a c := by
    funext a b c; show K a b c = K a b c / 2 + K b a c / 2; rw [congrFun (hK b a) c]; ring
  have eQ : Q = fun a b c d e => (fun a b c d e => Q a b c d e / 2) a b c d e
      + (fun a b c d e => Q a b c d e / 2) a b c e d := by
    funext a b c d e; show Q a b c d e = Q a b c d e / 2 + Q a b c e d / 2; rw [hQ a b c e d]; ring
  rw [eK, eQ]
  exact bianchi_sym _ P _ i m s

set_option maxHeartbeats 40000000 in
/-- Contracting the identity with g^{is}: Σ_k ∇_k X^k_m + Σ_k ∇_k G^k_m − ∂G/∂x_m, where
X^k_m = Σ_is g^{is} {ik, ms}, G^k_m = Σ_i g^{ik} G_im and G = Σ_is g^{is} G_is, is
Σ_is g^{is} (the identity). Pure algebra: no symmetry is used. -/
theorem contract_alg (K : Fin 4 → Fin 4 → Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (G : Fin 4 → Fin 4 → ℝ) (dG : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (dRm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (m : Fin 4) :
    cN K (fun k m => ∑ i, ∑ s, H i s * Rm i k m s)
        (fun k m c => ∑ i, ∑ s, (cdH K H i s c * Rm i k m s + H i s * dRm i k m s c)) m
      + cN K (fun k m => ∑ i, H i k * G i m) (fun k m c => ∑ i, (cdH K H i k c * G i m + H i k * dG i m c)) m
      - ∑ i, ∑ s, (cdH K H i s m * G i s + H i s * dG i s m)
      = ∑ i, ∑ s, H i s * bianchi K G dG Rm dRm i m s := by
  simp only [cN, cdH, bianchi, cG, cRm, Fin.sum_univ_four]
  ring

/-- Raising the divergence: for T^{νs} = c (½ g^{νs} G − Σ_a g^{νa} Y^s_a), with the derivatives of
g^{νs} from `cdH`, the divergence (5) is c Σ_a g^{μa} (½ ∂G/∂x_a − Σ_k ∇_k Y^k_a). No symmetry is used. -/
theorem div_alg (K : Fin 4 → Fin 4 → Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) (Y : Fin 4 → Fin 4 → ℝ)
    (dY : Fin 4 → Fin 4 → Fin 4 → ℝ) (Gs : ℝ) (dGs : Fin 4 → ℝ) (c : ℝ) (μ : Fin 4) :
    ∑ s, c * (1 / 2 * (cdH K H μ s s * Gs + H μ s * dGs s)
        - ∑ a, (cdH K H μ a s * Y s a + H μ a * dY s a s))
      + ∑ s, ∑ τ, K s τ μ * (c * (1 / 2 * (H τ s * Gs) - ∑ a, H τ a * Y s a))
      + ∑ s, ∑ τ, K s τ s * (c * (1 / 2 * (H μ τ * Gs) - ∑ a, H μ a * Y τ a))
      = c * ∑ a, H μ a * (1 / 2 * dGs a - cN K Y dY a) := by
  simp only [cN, cdH, Fin.sum_univ_four]
  ring

/-! ## The symmetries of (ik, lm) at a point -/

/-- (ik, lm) of (10) at a point, from D2 a b c d = ∂²g_ab/∂x_c∂x_d, B = [ab, c] and H = g^{ab}. -/
noncomputable def jR (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : Fin 4 → Fin 4 → ℝ) (i k l m : Fin 4) : ℝ :=
  1 / 2 * (D2 i m k l + D2 k l i m - D2 i l k m - D2 m k l i)
    + ∑ ρ, ∑ σ, H ρ σ * (B i m ρ * B k l σ - B i l ρ * B k m σ)

theorem riem_swap_sym (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h : Fin 4 → Fin 4 → ℝ) (i k l m : Fin 4) :
    let D2 := fun a b c e => d a b c e + d b a c e + d a b e c + d b a e c
    let H := fun a b => h a b + h b a
    jR D2 B H i k l m = jR D2 B H k i m l := by
  intro D2 H
  simp only [D2, H, jR, Fin.sum_univ_four]
  ring

theorem riem_pair_sym (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (b : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h : Fin 4 → Fin 4 → ℝ) (i k l m : Fin 4) :
    let D2 := fun a b c e => d a b c e + d b a c e + d a b e c + d b a e c
    let B := fun a e c => b a e c + b e a c
    let H := fun a b => h a b + h b a
    jR D2 B H i k l m = jR D2 B H l m i k := by
  intro D2 B H
  simp only [D2, B, H, jR, Fin.sum_univ_four]
  ring

section Symm

variable {D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {B : Fin 4 → Fin 4 → Fin 4 → ℝ}
  {H : Fin 4 → Fin 4 → ℝ}

theorem eD2 (h1 : ∀ a b c d, D2 a b c d = D2 b a c d) (h2 : ∀ a b c d, D2 a b c d = D2 a b d c) :
    D2 = fun a b c e => (fun a b c e => D2 a b c e / 4) a b c e + (fun a b c e => D2 a b c e / 4) b a c e
      + (fun a b c e => D2 a b c e / 4) a b e c + (fun a b c e => D2 a b c e / 4) b a e c := by
  funext a b c e
  show D2 a b c e = D2 a b c e / 4 + D2 b a c e / 4 + D2 a b e c / 4 + D2 b a e c / 4
  rw [← h1 a b c e, ← h2 a b c e, ← h1 a b e c, ← h2 a b c e]
  ring

theorem eH (hH : ∀ a b, H a b = H b a) :
    H = fun a b => (fun a b => H a b / 2) a b + (fun a b => H a b / 2) b a := by
  funext a b
  show H a b = H a b / 2 + H b a / 2
  rw [← hH a b]
  ring

theorem eB (hB : ∀ a b c, B a b c = B b a c) :
    B = fun a e c => (fun a e c => B a e c / 2) a e c + (fun a e c => B a e c / 2) e a c := by
  funext a e c
  show B a e c = B a e c / 2 + B e a c / 2
  rw [← hB a e c]
  ring

/-- (ik, lm) = (ki, ml). -/
theorem riem_swap_alg (h1 : ∀ a b c d, D2 a b c d = D2 b a c d) (h2 : ∀ a b c d, D2 a b c d = D2 a b d c)
    (hH : ∀ a b, H a b = H b a) (i k l m : Fin 4) : jR D2 B H i k l m = jR D2 B H k i m l := by
  rw [eD2 h1 h2, eH hH]
  exact riem_swap_sym _ B _ i k l m

/-- (ik, lm) = (lm, ik). -/
theorem riem_pair_alg (h1 : ∀ a b c d, D2 a b c d = D2 b a c d) (h2 : ∀ a b c d, D2 a b c d = D2 a b d c)
    (hB : ∀ a b c, B a b c = B b a c) (hH : ∀ a b, H a b = H b a) (i k l m : Fin 4) :
    jR D2 B H i k l m = jR D2 B H l m i k := by
  rw [eD2 h1 h2, eB hB, eH hH]
  exact riem_pair_sym _ _ _ i k l m

end Symm

/-- Σ_is g^{is} Σ_ρ g^{kρ} R_{iρms} = Σ_i g^{ik} Σ_ab g^{ab} R_{iabm} when R_{ikl m} = R_{kiml}. -/
theorem X_alg {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {H : Fin 4 → Fin 4 → ℝ}
    (hR : ∀ i k l m, R i k l m = R k i m l) (hH : ∀ a b, H a b = H b a) (k m : Fin 4) :
    ∑ i, ∑ s, H i s * ∑ ρ, H k ρ * R i ρ m s = ∑ i, H i k * ∑ a, ∑ b, H a b * R i a b m := by
  have eR : R = fun i k l m => (fun i k l m => R i k l m / 2) i k l m + (fun i k l m => R i k l m / 2) k i m l := by
    funext i k l m
    show R i k l m = R i k l m / 2 + R k i m l / 2
    rw [← hR i k l m]
    ring
  rw [eR, eH hH]
  simp only [Fin.sum_univ_four]
  ring

/-- Σ_kl g^{kl} R_{mkli} = Σ_kl g^{kl} R_{iklm} when R_{iklm} = R_{kiml} = R_{lmik}. -/
theorem ricci_alg {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {H : Fin 4 → Fin 4 → ℝ}
    (hR1 : ∀ i k l m, R i k l m = R k i m l) (hR2 : ∀ i k l m, R i k l m = R l m i k)
    (hH : ∀ a b, H a b = H b a) (i m : Fin 4) :
    ∑ k, ∑ l, H k l * R m k l i = ∑ k, ∑ l, H k l * R i k l m := by
  have eR : R = fun i k l m => (fun i k l m => R i k l m / 4) i k l m + (fun i k l m => R i k l m / 4) k i m l
      + (fun i k l m => R i k l m / 4) l m i k + (fun i k l m => R i k l m / 4) m l k i := by
    funext i k l m
    show R i k l m = R i k l m / 4 + R k i m l / 4 + R l m i k / 4 + R m l k i / 4
    rw [← hR1 i k l m, ← hR2 i k l m, hR1 m l k i, ← hR2 i k l m]
    ring
  rw [eR, eH hH]
  simp only [Fin.sum_univ_four]
  ring


/-! ## Algebra of (7), (7a) -/

/-- The lowered divergence of (5) less Σ_λ ∂T^λ_σ/∂x_λ: `D a b c` is ∂g_ab/∂x_c, `T` is T_μν. -/
theorem alg7 (H : Fin 4 → Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ a b, H a b = H b a) (hD : ∀ a b, D a b = D b a) (hT : ∀ a b, T a b = T b a) (σ : Fin 4) :
    ∑ s, ∑ τ, 1 / 2 * (D s σ τ + D τ σ s - D s τ σ) * (∑ a, ∑ b, H τ a * H s b * T a b)
      - ∑ s, ∑ μ, (∑ a, ∑ b, H μ a * H s b * T a b) * D σ μ s
      = 1 / 2 * ∑ μ, ∑ ν, (-∑ p, ∑ q, H μ p * D p q σ * H q ν) * T μ ν := by
  obtain ⟨h10, h20, h30, h21, h31, h32⟩ := canon H hH
  obtain ⟨d10, d20, d30, d21, d31, d32⟩ := canon D hD
  obtain ⟨t10, t20, t30, t21, t31, t32⟩ := canon T hT
  fin_cases σ <;> simp only [Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    h10, h20, h30, h21, h31, h32, d10, d20, d30, d21, d31, d32, t10, t20, t30, t21, t31, t32] <;> ring

/-- The right sides of (7) and (7a), with ∂g^{μν}/∂x_σ from the compatibility relation
(`A ρ μ` is Γ^μ_σρ). -/
theorem alg7a (H : Fin 4 → Fin 4 → ℝ) (A : Fin 4 → Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ a b, H a b = H b a) (hT : ∀ a b, T a b = T b a) :
    -(1 / 2) * ∑ μ, ∑ ν, (∑ ρ, (A ρ μ * H ρ ν + A ρ ν * H μ ρ)) * T μ ν
      = -∑ μ, ∑ ν, A ν μ * ∑ ρ, H ρ ν * T μ ρ := by
  obtain ⟨h10, h20, h30, h21, h31, h32⟩ := canon H hH
  obtain ⟨t10, t20, t30, t21, t31, t32⟩ := canon T hT
  simp only [Fin.sum_univ_four, Fin.isValue, h10, h20, h30, h21, h31, h32, t10, t20, t30, t21, t31, t32]
  ring

/-! ## Contractions with g^{μν} at a point -/

section Point

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt}

/-- Σ_m g_im g^{mq} = δ_iq. -/
theorem mul_inv_apply (hd : (g x).det ≠ 0) (i q : Fin 4) :
    ∑ m, g x i m * (g x)⁻¹ m q = if i = q then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hd)) i) q
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

/-- Σ_ρσ g^{ρσ} g_ρσ = 4. -/
theorem trace_inv (hd : (g x).det ≠ 0) (hsx : ∀ μ ν, g x μ ν = g x ν μ) :
    ∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * g x ρ σ = 4 := by
  have h : ∀ ρ, ∑ σ, (g x)⁻¹ ρ σ * g x ρ σ = 1 := fun ρ => by
    have e := mul_inv_apply hd ρ ρ
    simp only [↓reduceIte] at e
    rw [← e]
    exact Finset.sum_congr rfl fun σ _ => by rw [inv_symm hsx ρ σ, mul_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Solving R_im = −κ(T_im − ½ g_im T) for T_im: `T0` solves it, and every solution is `T0`. -/
theorem solve_T (hd : (g x).det ≠ 0) (hsx : ∀ μ ν, g x μ ν = g x ν μ) (R T0 : Fin 4 → Fin 4 → Pt → ℝ)
    {κ : ℝ} (hκ : κ ≠ 0) (hT0 : ∀ i m, T0 i m x = (1 / 2 * g x i m * scal g R x - R i m x) / κ) :
    (∀ i m, R i m x = -κ * (T0 i m x - 1 / 2 * g x i m * scal g T0 x))
      ∧ ∀ T : Fin 4 → Fin 4 → Pt → ℝ,
          (∀ i m, R i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)) → ∀ i m, T i m x = T0 i m x := by
  have htr := trace_inv hd hsx
  have hsc : scal g T0 x = scal g R x / κ := by
    calc scal g T0 x = ∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * T0 ρ σ x := rfl
      _ = ∑ ρ, ∑ σ, (scal g R x / (2 * κ) * ((g x)⁻¹ ρ σ * g x ρ σ) - κ⁻¹ * ((g x)⁻¹ ρ σ * R ρ σ x)) :=
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by rw [hT0]; ring
      _ = scal g R x / (2 * κ) * ∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * g x ρ σ
            - κ⁻¹ * ∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * R ρ σ x := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = scal g R x / κ := by
          rw [htr]
          show _ - κ⁻¹ * scal g R x = _
          field_simp
          ring
  refine ⟨fun i m => ?_, fun T hT i m => ?_⟩
  · rw [hsc, hT0]
    field_simp
    ring
  · have e : ∀ ρ σ, (g x)⁻¹ ρ σ * R ρ σ x
        = -κ * ((g x)⁻¹ ρ σ * T ρ σ x) + κ * scal g T x / 2 * ((g x)⁻¹ ρ σ * g x ρ σ) :=
      fun ρ σ => by rw [hT ρ σ]; ring
    have hsT : scal g R x = κ * scal g T x := by
      calc scal g R x = ∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * R ρ σ x := rfl
        _ = -κ * ∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * T ρ σ x
              + κ * scal g T x / 2 * ∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * g x ρ σ := by
            simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = κ * scal g T x := by
            rw [htr]
            show -κ * scal g T x + _ = _
            ring
    rw [hT0, hsT, hT i m]
    field_simp
    ring

end Point

/-! ## (2a), (6) -/

theorem eq2a_T : Eq2a_T := fun _ g _ hs hdet κ hκ x hx =>
  solve_T (hdet x hx) (hs x hx) (ricci g) (T2a g κ) hκ fun _ _ => rfl

theorem eq6_T : Eq6_T := fun _ g _ hs hdet κ hκ x hx =>
  solve_T (hdet x hx) (hs x hx) (L16a g) (T6 g κ) hκ fun _ _ => rfl

/-! ## The relation before (8) -/

/-- Where √−g = 1 on an open set, ∂ lg√−g/∂x_τ = 0. -/
theorem pd_lgs_zero {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {x : Pt} (hU : IsOpen U)
    (h1 : ∀ y ∈ U, (g y).det = -1) (hx : x ∈ U) (τ : Fin 4) :
    pd (fun y => Real.log (Real.sqrt (-(g y).det))) τ x = 0 := by
  have hev : (fun y => Real.log (Real.sqrt (-(g y).det))) =ᶠ[𝓝 x] fun _ => Real.log (Real.sqrt (-(-1))) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [h1 y hy]
  rw [pd_eq_of_eventuallyEq hev, pd_const]

theorem eq845 : Eq845 := by
  intro U g hU hC1 hs hneg x hx σ
  have hd : (g x).det ≠ 0 := (hneg x hx).ne
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hneg y hy).ne
  have hG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => ((hC1 i j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hH := inv_symm (hs x hx)
  refine ⟨?_, fun h1 => pd_lgs_zero hU h1 hx σ⟩
  rw [← (eq6 U g hU hC1 hs hneg x hx σ).2.2]
  simp only [pd_inv hU hx hG hdet]
  have key : ∀ p q, ∑ i, ∑ m, g x i m * ((g x)⁻¹ i p * (g x)⁻¹ q m) = (g x)⁻¹ q p := by
    intro p q
    have e : ∀ i, ∑ m, g x i m * ((g x)⁻¹ i p * (g x)⁻¹ q m) = (g x)⁻¹ i p * ∑ m, g x i m * (g x)⁻¹ m q := by
      intro i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [hH q m]; ring
    simp only [e, mul_inv_apply hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have e1 : ∑ i, ∑ m, g x i m * -∑ p, ∑ q, (g x)⁻¹ i p * pd (fun y => g y p q) σ x * (g x)⁻¹ q m
      = -∑ p, ∑ q, pd (fun y => g y p q) σ x * ∑ i, ∑ m, g x i m * ((g x)⁻¹ i p * (g x)⁻¹ q m) := by
    simp only [Fin.sum_univ_four]
    ring
  have e2 : ∑ p, ∑ q, pd (fun y => g y p q) σ x * (g x)⁻¹ q p
      = ∑ α, ∑ s, (g x)⁻¹ s α * pd (fun y => g y s α) σ x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [hH q p]; ring
  rw [e1]
  simp only [key]
  rw [e2]
  ring

/-! ## (7), (7a) -/

section Seven

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}

/-- The divergence (5) of T^{μν} = `up g T`, with the multi-index of rank 1 written out. -/
theorem div5_up (T : Fin 4 → Fin 4 → Pt → ℝ) (μ : Fin 4) (x : Pt) :
    div5 g 1 (up g T) ![μ] x = ∑ s, pd (up g T ![μ] s) s x + ∑ s, ∑ τ, chr g s τ μ x * up g T ![τ] s x
      + ∑ s, ∑ τ, chr g s τ s x * up g T ![μ] τ x := by
  have hu : ∀ τ : Fin 4, Function.update ![μ] (0 : Fin 1) τ = ![τ] := fun τ => by
    funext i
    fin_cases i
    simp
  simp only [div5, Fin.sum_univ_one, hu, Matrix.cons_val_zero]

/-- Σ_μ g_σμ T^{μs} = T^s_σ. -/
theorem lower_up {y : Pt} (hd : (g y).det ≠ 0) (hsy : ∀ μ ν, g y μ ν = g y ν μ)
    (T : Fin 4 → Fin 4 → Pt → ℝ) (σ s : Fin 4) :
    ∑ μ, g y σ μ * up g T ![μ] s y = Tmix g T s σ y := by
  have e : ∀ μ, up g T ![μ] s y = ∑ a, (g y)⁻¹ μ a * ∑ b, (g y)⁻¹ s b * T a b y := fun μ => by
    simp only [up, Matrix.cons_val_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [e]
  rw [lower_contract hd (fun a => ∑ b, (g y)⁻¹ s b * T a b y) σ]
  exact Finset.sum_congr rfl fun b _ => by rw [inv_symm hsy s b]

end Seven

set_option maxHeartbeats 1000000 in
theorem eq7_7a : Eq7_7a := by
  intro U g hU hC1 hs hdet1 T hTs hTd x hx
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => by rw [hdet1 y hy]; norm_num
  have hneg : ∀ y ∈ U, (g y).det < 0 := fun y hy => by rw [hdet1 y hy]; norm_num
  have hd := hdet x hx
  have hG : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => ((hC1 i j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hI := differentiableAt_inv hG hd
  have hH := inv_symm (hs x hx)
  have hup : ∀ ν s, DifferentiableAt ℝ (up g T ![ν] s) x := fun ν s =>
    DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((hI _ a).fun_mul (hI s b)).fun_mul (hTd x hx a b)
  -- Σ_s {sτ, s} = ∂ lg√−g/∂x_τ = 0
  have hlog : ∀ τ, ∑ s, chr g s τ s x = 0 := fun τ => by
    rw [(eq6 U g hU hC1 hs hneg x hx τ).1, (eq6 U g hU hC1 hs hneg x hx τ).2.1,
      (eq6 U g hU hC1 hs hneg x hx τ).2.2, pd_lgs_zero hU hdet1 hx τ]
  have hC : ∀ μ, ∑ s, ∑ τ, chr g s τ s x * up g T ![μ] τ x = 0 := fun μ => by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun τ _ => by rw [← Finset.sum_mul, hlog τ, zero_mul]
  have h1 : ∀ σ, ∑ μ, g x σ μ * div5 g 1 (up g T) ![μ] x
      = ∑ l, pd (Tmix g T l σ) l x + 1 / 2 * ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν) σ x * T μ ν x := by
    intro σ
    have hA : ∀ s, ∑ μ, g x σ μ * pd (up g T ![μ] s) s x
        = pd (Tmix g T s σ) s x - ∑ μ, up g T ![μ] s x * pd (fun y => g y σ μ) s x := by
      intro s
      have hev : Tmix g T s σ =ᶠ[𝓝 x] fun y => ∑ μ, g y σ μ * up g T ![μ] s y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (lower_up (hdet y hy) (hs y hy) T σ s).symm
      rw [pd_eq_of_eventuallyEq hev, pd_sum fun μ => (hG σ μ).fun_mul (hup μ s), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pd_mul (hG σ μ) (hup μ s)]
      ring
    have hB : ∑ μ, g x σ μ * ∑ s, ∑ τ, chr g s τ μ x * up g T ![τ] s x
        = ∑ s, ∑ τ, br g s τ σ x * up g T ![τ] s x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← lower_chr hd s τ σ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ _ => by ring
    have hsplit : ∑ μ, g x σ μ * div5 g 1 (up g T) ![μ] x
        = ∑ s, ∑ μ, g x σ μ * pd (up g T ![μ] s) s x
          + ∑ μ, g x σ μ * ∑ s, ∑ τ, chr g s τ μ x * up g T ![τ] s x := by
      simp only [div5_up, hC, add_zero, mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ rfl
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsplit, hB]
    simp only [hA, Finset.sum_sub_distrib]
    have key := alg7 (fun a b => (g x)⁻¹ a b) (fun a b c => pd (fun y => g y a b) c x) (fun a b => T a b x)
      hH (fun a b => funext fun c => pd_symm hU hs hx a b c) (fun a b => hTs x hx a b) σ
    simp only [up, br, Matrix.cons_val_zero, pd_inv hU hx hG hdet] at key ⊢
    linarith
  have h3 : ∀ σ, -(1 / 2) * ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν) σ x * T μ ν x
      = -∑ μ, ∑ ν, Γ g σ ν μ x * Tmix g T ν μ x := by
    intro σ
    have hc := fun μ ν => compat_field hU hC1 hs hdet hx σ μ ν
    simp only [gd] at hc
    simp only [hc, Tmix]
    exact alg7a (fun a b => (g x)⁻¹ a b) (fun a b => Γ g σ a b x) (fun a b => T a b x) hH
      (fun a b => hTs x hx a b)
  refine ⟨h1, ⟨fun h σ => ?_, fun h μ => ?_⟩, h3⟩
  · have := h1 σ
    simp only [h, mul_zero, Finset.sum_const_zero] at this
    linarith
  · have h0 : ∀ σ, ∑ ν, g x σ ν * div5 g 1 (up g T) ![ν] x = 0 := fun σ => by rw [h1 σ, h σ]; ring
    have := inv_contract hd (fun ν => div5 g 1 (up g T) ![ν] x) μ
    simp only [h0, mul_zero, Finset.sum_const_zero] at this
    exact this.symm


/-! ## The contraction and the divergence with the arrays named -/

theorem contract_alg' {K : Fin 4 → Fin 4 → Fin 4 → ℝ} {H : Fin 4 → Fin 4 → ℝ} {G : Fin 4 → Fin 4 → ℝ}
    {dG : Fin 4 → Fin 4 → Fin 4 → ℝ} {Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {dRm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {X Y : Fin 4 → Fin 4 → ℝ}
    {dX dY : Fin 4 → Fin 4 → Fin 4 → ℝ} {dS : Fin 4 → ℝ}
    (hX : ∀ k m, X k m = ∑ i, ∑ s, H i s * Rm i k m s)
    (hdX : ∀ k m c, dX k m c = ∑ i, ∑ s, (cdH K H i s c * Rm i k m s + H i s * dRm i k m s c))
    (hY : ∀ k m, Y k m = ∑ i, H i k * G i m)
    (hdY : ∀ k m c, dY k m c = ∑ i, (cdH K H i k c * G i m + H i k * dG i m c))
    (hdS : ∀ c, dS c = ∑ i, ∑ s, (cdH K H i s c * G i s + H i s * dG i s c)) (m : Fin 4) :
    cN K X dX m + cN K Y dY m - dS m = ∑ i, ∑ s, H i s * bianchi K G dG Rm dRm i m s := by
  have eX : X = fun k m => ∑ i, ∑ s, H i s * Rm i k m s := funext fun k => funext fun m => hX k m
  have edX : dX = fun k m c => ∑ i, ∑ s, (cdH K H i s c * Rm i k m s + H i s * dRm i k m s c) :=
    funext fun k => funext fun m => funext fun c => hdX k m c
  have eY : Y = fun k m => ∑ i, H i k * G i m := funext fun k => funext fun m => hY k m
  have edY : dY = fun k m c => ∑ i, (cdH K H i k c * G i m + H i k * dG i m c) :=
    funext fun k => funext fun m => funext fun c => hdY k m c
  subst eX edX eY edY
  rw [hdS]
  exact contract_alg K H G dG Rm dRm m

theorem div_alg' {K : Fin 4 → Fin 4 → Fin 4 → ℝ} {H Y : Fin 4 → Fin 4 → ℝ} {dY : Fin 4 → Fin 4 → Fin 4 → ℝ}
    {Gs : ℝ} {dGs : Fin 4 → ℝ} {c : ℝ} {W : Fin 4 → Fin 4 → ℝ} {dW : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hW : ∀ ν s, W ν s = c * (1 / 2 * (H ν s * Gs) - ∑ a, H ν a * Y s a))
    (hdW : ∀ ν s e, dW ν s e = c * (1 / 2 * (cdH K H ν s e * Gs + H ν s * dGs e)
      - ∑ a, (cdH K H ν a e * Y s a + H ν a * dY s a e))) (μ : Fin 4) :
    ∑ s, dW μ s s + ∑ s, ∑ τ, K s τ μ * W τ s + ∑ s, ∑ τ, K s τ s * W μ τ
      = c * ∑ a, H μ a * (1 / 2 * dGs a - cN K Y dY a) := by
  simp only [hW, hdW]
  exact div_alg K H Y dY Gs dGs c μ

/-! ## Along a C³ field -/

/-- The right side of the first (13) as a function of the point. -/
noncomputable def e13 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (i k l m : Fin 4) (y : Pt) : ℝ :=
  pd (chr g i l k) m y - pd (chr g i m k) l y
    + ∑ ρ, (chr g i l ρ y * chr g ρ m k y - chr g i m ρ y * chr g ρ l k y)

/-- {ab, c} at x. -/
noncomputable def Kx (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (a b c : Fin 4) : ℝ := chr g a b c x

/-- ∂{ab, c}/∂x_d at x. -/
noncomputable def Px (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (a b c d : Fin 4) : ℝ :=
  pd (chr g a b c) d x

/-- ∂²{ab, c}/∂x_d∂x_e at x. -/
noncomputable def Qx (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (a b c d e : Fin 4) : ℝ :=
  pd (pd (chr g a b c) d) e x

/-- g^{ab} at x. -/
noncomputable def Hx (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (a b : Fin 4) : ℝ := (g x)⁻¹ a b

/-- G^k_m = Σ_i g^{ik} G_im. -/
noncomputable def Gmix (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (k m : Fin 4) (y : Pt) : ℝ :=
  ∑ i, (g y)⁻¹ i k * ricci g i m y

/-- X^k_m = Σ_is g^{is} {ik, ms}. -/
noncomputable def Xmix (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (k m : Fin 4) (y : Pt) : ℝ :=
  ∑ i, ∑ s, (g y)⁻¹ i s * curly g i k m s y

section Field3

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
  (hU : IsOpen U) (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U)
  (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0)
include hU hC3 hs hdet

-- Every lemma of this section takes the four hypotheses on the field, so that the calls read alike.
set_option linter.unusedSectionVars false

theorem C2_of_C3 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U := fun μ ν => (hC3 μ ν).of_le (by norm_num)

theorem C1_of_C3 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U := fun μ ν => (hC3 μ ν).of_le (by norm_num)

theorem chr_C2 {y : Pt} (hy : y ∈ U) (a b c : Fin 4) : ContDiffAt ℝ 2 (chr g a b c) y := by
  have h3 : ∀ i j, ContDiffAt ℝ 3 (fun z => g z i j) y := fun i j => (hC3 i j).contDiffAt (hU.mem_nhds hy)
  have hI : ∀ i j, ContDiffAt ℝ 2 (fun z => (g z)⁻¹ i j) y :=
    fun i j => (contDiffAt_inv h3 (hdet y hy) i j).of_le (by norm_num)
  have hp : ∀ i j e, ContDiffAt ℝ 2 (pd (fun z => g z i j) e) y :=
    fun i j e => contDiffAt_pd (h3 i j) (by norm_num) e
  have hbr : ∀ m n α, ContDiffAt ℝ 2 (br g m n α) y := fun m n α => by
    show ContDiffAt ℝ 2 (fun z => 1 / 2 * (pd (fun w => g w m α) n z + pd (fun w => g w n α) m z
      - pd (fun w => g w m n) α z)) y
    exact contDiffAt_const.mul (((hp m α n).add (hp n α m)).sub (hp m n α))
  show ContDiffAt ℝ 2 (fun z => ∑ α, (g z)⁻¹ c α * br g a b α z) y
  exact ContDiffAt.sum fun α _ => (hI c α).mul (hbr a b α)

theorem chr_d {y : Pt} (hy : y ∈ U) (a b c : Fin 4) : DifferentiableAt ℝ (chr g a b c) y :=
  (chr_C2 hU hC3 hs hdet hy a b c).differentiableAt two_ne_zero

theorem pdchr_d {y : Pt} (hy : y ∈ U) (a b c d : Fin 4) : DifferentiableAt ℝ (pd (chr g a b c) d) y :=
  differentiableAt_pd (chr_C2 hU hC3 hs hdet hy a b c) d

theorem curly_ev {y : Pt} (hy : y ∈ U) (i k l m : Fin 4) : curly g i k l m =ᶠ[𝓝 y] e13 g i k l m := by
  filter_upwards [hU.mem_nhds hy] with z hz using eq13 U g hU (C2_of_C3 hU hC3 hs hdet) hs hdet z hz i k l m

theorem e13_d {y : Pt} (hy : y ∈ U) (i k l m : Fin 4) : DifferentiableAt ℝ (e13 g i k l m) y := by
  have hK := chr_d hU hC3 hs hdet hy
  have hP := pdchr_d hU hC3 hs hdet hy
  show DifferentiableAt ℝ (fun z => pd (chr g i l k) m z - pd (chr g i m k) l z
    + ∑ ρ, (chr g i l ρ z * chr g ρ m k z - chr g i m ρ z * chr g ρ l k z)) y
  exact ((hP i l k m).fun_sub (hP i m k l)).fun_add (DifferentiableAt.fun_sum fun ρ _ =>
    ((hK i l ρ).fun_mul (hK ρ m k)).fun_sub ((hK i m ρ).fun_mul (hK ρ l k)))

theorem curly_d {y : Pt} (hy : y ∈ U) (i k l m : Fin 4) : DifferentiableAt ℝ (curly g i k l m) y :=
  (e13_d hU hC3 hs hdet hy i k l m).congr_of_eventuallyEq (curly_ev hU hC3 hs hdet hy i k l m)

theorem ricci_ev {y : Pt} (hy : y ∈ U) (i m : Fin 4) :
    ricci g i m =ᶠ[𝓝 y] fun z => ∑ l, curly g i l l m z := by
  filter_upwards [hU.mem_nhds hy] with z hz using (eq12_13 U g hU (C2_of_C3 hU hC3 hs hdet) hs hdet z hz i m).1

theorem ricci_d {y : Pt} (hy : y ∈ U) (i m : Fin 4) : DifferentiableAt ℝ (ricci g i m) y :=
  (DifferentiableAt.fun_sum fun l _ => curly_d hU hC3 hs hdet hy i l l m).congr_of_eventuallyEq
    (ricci_ev hU hC3 hs hdet hy i m)

/-! ### The jets at x -/

theorem curly_jet {x : Pt} (hx : x ∈ U) (i k l m : Fin 4) :
    curly g i k l m x = jRm (Kx g x) (Px g x) i k l m :=
  eq13 U g hU (C2_of_C3 hU hC3 hs hdet) hs hdet x hx i k l m

theorem pd_curly {x : Pt} (hx : x ∈ U) (i k l m s : Fin 4) :
    pd (curly g i k l m) s x = jdRm (Kx g x) (Px g x) (Qx g x) i k l m s := by
  have hK := chr_d hU hC3 hs hdet hx
  have hP := pdchr_d hU hC3 hs hdet hx
  rw [pd_eq_of_eventuallyEq (curly_ev hU hC3 hs hdet hx i k l m)]
  show pd (fun z => pd (chr g i l k) m z - pd (chr g i m k) l z
    + ∑ ρ, (chr g i l ρ z * chr g ρ m k z - chr g i m ρ z * chr g ρ l k z)) s x = _
  rw [pd_add ((hP i l k m).fun_sub (hP i m k l)) (DifferentiableAt.fun_sum fun ρ _ =>
      ((hK i l ρ).fun_mul (hK ρ m k)).fun_sub ((hK i m ρ).fun_mul (hK ρ l k))),
    pd_sub (hP i l k m) (hP i m k l),
    pd_sum fun ρ => ((hK i l ρ).fun_mul (hK ρ m k)).fun_sub ((hK i m ρ).fun_mul (hK ρ l k))]
  simp only [jdRm, Kx, Px, Qx]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pd_sub ((hK i l ρ).fun_mul (hK ρ m k)) ((hK i m ρ).fun_mul (hK ρ l k)), pd_mul (hK i l ρ) (hK ρ m k),
    pd_mul (hK i m ρ) (hK ρ l k)]
  ring

theorem ricci_jet {x : Pt} (hx : x ∈ U) (i m : Fin 4) : ricci g i m x = jG (Kx g x) (Px g x) i m := by
  rw [(eq12_13 U g hU (C2_of_C3 hU hC3 hs hdet) hs hdet x hx i m).1]
  exact Finset.sum_congr rfl fun l _ => curly_jet hU hC3 hs hdet hx i l l m

theorem pd_ricci {x : Pt} (hx : x ∈ U) (i m s : Fin 4) :
    pd (ricci g i m) s x = jdG (Kx g x) (Px g x) (Qx g x) i m s := by
  rw [pd_eq_of_eventuallyEq (ricci_ev hU hC3 hs hdet hx i m), pd_sum fun l => curly_d hU hC3 hs hdet hx i l l m]
  exact Finset.sum_congr rfl fun l _ => pd_curly hU hC3 hs hdet hx i l l m s

/-- The contracted second Bianchi identity at every point of U. -/
theorem bianchi_field {x : Pt} (hx : x ∈ U) (i m s : Fin 4) :
    bianchi (Kx g x) (jG (Kx g x) (Px g x)) (jdG (Kx g x) (Px g x) (Qx g x)) (jRm (Kx g x) (Px g x))
      (jdRm (Kx g x) (Px g x) (Qx g x)) i m s = 0 :=
  bianchi_jet (Px g x) (fun a b => funext fun c => chr_symm hU hs hx a b c)
    (fun a b c d e => pd2_comm (chr_C2 hU hC3 hs hdet hx a b c) d e) i m s

theorem pd_inv_jet {x : Pt} (hx : x ∈ U) (a b c : Fin 4) :
    pd (fun y => (g y)⁻¹ a b) c x = cdH (Kx g x) (Hx g x) a b c := by
  have h := compat_field hU (C1_of_C3 hU hC3 hs hdet) hs hdet hx c a b
  simp only [gd, Γ] at h
  rw [h]
  simp only [cdH, Kx, Hx, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-! ### The symmetries of (ik, lm) and of G_im -/

theorem br_symm' {y : Pt} (hy : y ∈ U) (a b c : Fin 4) : br g a b c y = br g b a c y := by
  simp only [br]
  rw [pd_symm hU hs hy a b c]
  ring

theorem riem_swap {y : Pt} (hy : y ∈ U) (i k l m : Fin 4) : riem g i k l m y = riem g k i m l y :=
  riem_swap_alg (D2 := fun a b c d => pd2 (fun z => g z a b) c d y) (B := fun a b c => br g a b c y)
    (H := fun a b => (g y)⁻¹ a b) (fun a b c d => pd2_symm hU hs hy a b c d)
    (fun a b c d => pd2_comm (C2at hU (C2_of_C3 hU hC3 hs hdet) hy a b) c d) (inv_symm (hs y hy)) i k l m

theorem riem_pair {y : Pt} (hy : y ∈ U) (i k l m : Fin 4) : riem g i k l m y = riem g l m i k y :=
  riem_pair_alg (D2 := fun a b c d => pd2 (fun z => g z a b) c d y) (B := fun a b c => br g a b c y)
    (H := fun a b => (g y)⁻¹ a b) (fun a b c d => pd2_symm hU hs hy a b c d)
    (fun a b c d => pd2_comm (C2at hU (C2_of_C3 hU hC3 hs hdet) hy a b) c d)
    (fun a b c => br_symm' hU hC3 hs hdet hy a b c) (inv_symm (hs y hy)) i k l m

/-- G_im = G_mi. -/
theorem ricci_symm {y : Pt} (hy : y ∈ U) (i m : Fin 4) : ricci g i m y = ricci g m i y :=
  (ricci_alg (R := fun i k l m => riem g i k l m y) (H := fun a b => (g y)⁻¹ a b)
    (riem_swap hU hC3 hs hdet hy) (riem_pair hU hC3 hs hdet hy) (inv_symm (hs y hy)) i m).symm

/-- X^k_m = G^k_m. -/
theorem X_eq {y : Pt} (hy : y ∈ U) (k m : Fin 4) : Xmix g k m y = Gmix g k m y :=
  X_alg (R := fun i k l m => riem g i k l m y) (H := fun a b => (g y)⁻¹ a b)
    (riem_swap hU hC3 hs hdet hy) (inv_symm (hs y hy)) k m

theorem Xmix_ev {x : Pt} (hx : x ∈ U) (k m : Fin 4) : Xmix g k m =ᶠ[𝓝 x] Gmix g k m := by
  filter_upwards [hU.mem_nhds hx] with y hy using X_eq hU hC3 hs hdet hy k m

/-! ### Derivatives of the contractions at x -/

theorem Gmix_d {y : Pt} (hy : y ∈ U) (k m : Fin 4) : DifferentiableAt ℝ (Gmix g k m) y := by
  show DifferentiableAt ℝ (fun z => ∑ i, (g z)⁻¹ i k * ricci g i m z) y
  exact DifferentiableAt.fun_sum fun i _ =>
    (inv_d hU (C2_of_C3 hU hC3 hs hdet) hdet hy i k).fun_mul (ricci_d hU hC3 hs hdet hy i m)

theorem scal_d {y : Pt} (hy : y ∈ U) : DifferentiableAt ℝ (scal g (ricci g)) y := by
  show DifferentiableAt ℝ (fun z => ∑ ρ, ∑ σ, (g z)⁻¹ ρ σ * ricci g ρ σ z) y
  exact DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
    (inv_d hU (C2_of_C3 hU hC3 hs hdet) hdet hy ρ σ).fun_mul (ricci_d hU hC3 hs hdet hy ρ σ)

theorem pd_Gmix {x : Pt} (hx : x ∈ U) (k m c : Fin 4) :
    pd (Gmix g k m) c x = ∑ i, (cdH (Kx g x) (Hx g x) i k c * jG (Kx g x) (Px g x) i m
      + Hx g x i k * jdG (Kx g x) (Px g x) (Qx g x) i m c) := by
  have hI := inv_d hU (C2_of_C3 hU hC3 hs hdet) hdet hx
  show pd (fun z => ∑ i, (g z)⁻¹ i k * ricci g i m z) c x = _
  rw [pd_sum fun i => (hI i k).fun_mul (ricci_d hU hC3 hs hdet hx i m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_mul (hI i k) (ricci_d hU hC3 hs hdet hx i m), pd_inv_jet hU hC3 hs hdet hx,
    pd_ricci hU hC3 hs hdet hx, ricci_jet hU hC3 hs hdet hx]
  simp only [Hx]
  ring

theorem pd_Xmix {x : Pt} (hx : x ∈ U) (k m c : Fin 4) :
    pd (Xmix g k m) c x = ∑ i, ∑ s, (cdH (Kx g x) (Hx g x) i s c * jRm (Kx g x) (Px g x) i k m s
      + Hx g x i s * jdRm (Kx g x) (Px g x) (Qx g x) i k m s c) := by
  have hI := inv_d hU (C2_of_C3 hU hC3 hs hdet) hdet hx
  show pd (fun z => ∑ i, ∑ s, (g z)⁻¹ i s * curly g i k m s z) c x = _
  rw [pd_sum2 fun i s => (hI i s).fun_mul (curly_d hU hC3 hs hdet hx i k m s)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [pd_mul (hI i s) (curly_d hU hC3 hs hdet hx i k m s), pd_inv_jet hU hC3 hs hdet hx,
    pd_curly hU hC3 hs hdet hx, curly_jet hU hC3 hs hdet hx]
  simp only [Hx]
  ring

theorem pd_scal {x : Pt} (hx : x ∈ U) (c : Fin 4) :
    pd (scal g (ricci g)) c x = ∑ i, ∑ s, (cdH (Kx g x) (Hx g x) i s c * jG (Kx g x) (Px g x) i s
      + Hx g x i s * jdG (Kx g x) (Px g x) (Qx g x) i s c) := by
  have hI := inv_d hU (C2_of_C3 hU hC3 hs hdet) hdet hx
  show pd (fun z => ∑ ρ, ∑ σ, (g z)⁻¹ ρ σ * ricci g ρ σ z) c x = _
  rw [pd_sum2 fun i s => (hI i s).fun_mul (ricci_d hU hC3 hs hdet hx i s)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [pd_mul (hI i s) (ricci_d hU hC3 hs hdet hx i s), pd_inv_jet hU hC3 hs hdet hx,
    pd_ricci hU hC3 hs hdet hx, ricci_jet hU hC3 hs hdet hx]
  simp only [Hx]
  ring

/-- The contracted Bianchi identity in mixed form: Σ_k ∇_k G^k_a = ½ ∂G/∂x_a. -/
theorem mixed_bianchi {x : Pt} (hx : x ∈ U) (a : Fin 4) :
    1 / 2 * pd (scal g (ricci g)) a x
      - cN (Kx g x) (fun k m => Gmix g k m x) (fun k m c => pd (Gmix g k m) c x) a = 0 := by
  have hX : ∀ k m, Gmix g k m x = ∑ i, ∑ s, Hx g x i s * jRm (Kx g x) (Px g x) i k m s := fun k m => by
    rw [← X_eq hU hC3 hs hdet hx k m]
    simp only [Xmix, Hx, curly_jet hU hC3 hs hdet hx]
  have hdX : ∀ k m c, pd (Gmix g k m) c x = ∑ i, ∑ s, (cdH (Kx g x) (Hx g x) i s c
      * jRm (Kx g x) (Px g x) i k m s + Hx g x i s * jdRm (Kx g x) (Px g x) (Qx g x) i k m s c) :=
    fun k m c => by
      rw [← pd_eq_of_eventuallyEq (Xmix_ev hU hC3 hs hdet hx k m) c]
      exact pd_Xmix hU hC3 hs hdet hx k m c
  have hY : ∀ k m, Gmix g k m x = ∑ i, Hx g x i k * jG (Kx g x) (Px g x) i m := fun k m => by
    simp only [Gmix, Hx, ricci_jet hU hC3 hs hdet hx]
  have h := contract_alg' (K := Kx g x) (H := Hx g x) (G := jG (Kx g x) (Px g x))
    (dG := jdG (Kx g x) (Px g x) (Qx g x)) (Rm := jRm (Kx g x) (Px g x))
    (dRm := jdRm (Kx g x) (Px g x) (Qx g x)) (X := fun k m => Gmix g k m x)
    (dX := fun k m c => pd (Gmix g k m) c x) (Y := fun k m => Gmix g k m x)
    (dY := fun k m c => pd (Gmix g k m) c x) (dS := fun c => pd (scal g (ricci g)) c x)
    hX hdX hY (pd_Gmix hU hC3 hs hdet hx) (pd_scal hU hC3 hs hdet hx) a
  simp only [bianchi_field hU hC3 hs hdet hx, mul_zero, Finset.sum_const_zero] at h
  linarith

/-! ### The T^{μν} of (2a) -/

/-- T^{νs} = κ⁻¹ (½ g^{νs} G − Σ_a g^{νa} G^s_a) for the T_im of (2a). -/
theorem up_T2a {y : Pt} (hy : y ∈ U) (κ : ℝ) (ν s : Fin 4) :
    up g (T2a g κ) ![ν] s y
      = κ⁻¹ * (1 / 2 * ((g y)⁻¹ ν s * scal g (ricci g) y) - ∑ a, (g y)⁻¹ ν a * Gmix g s a y) := by
  have hgH : ∀ a, ∑ b, (g y)⁻¹ s b * g y a b = if a = s then 1 else 0 := fun a => by
    rw [← mul_inv_apply (hdet y hy) a s]
    exact Finset.sum_congr rfl fun b _ => by rw [inv_symm (hs y hy) s b, mul_comm]
  have hR : ∀ a, ∑ b, (g y)⁻¹ s b * ricci g a b y = Gmix g s a y := fun a => by
    simp only [Gmix]
    exact Finset.sum_congr rfl fun b _ => by rw [inv_symm (hs y hy) s b, ricci_symm hU hC3 hs hdet hy a b]
  have e : ∀ a b, (g y)⁻¹ (![ν] 0) a * (g y)⁻¹ s b * T2a g κ a b y
      = κ⁻¹ * (1 / 2 * scal g (ricci g) y) * ((g y)⁻¹ ν a * ((g y)⁻¹ s b * g y a b))
        - κ⁻¹ * ((g y)⁻¹ ν a * ((g y)⁻¹ s b * ricci g a b y)) := fun a b => by
    simp only [T2a, Matrix.cons_val_zero]
    ring
  show ∑ a, ∑ b, (g y)⁻¹ (![ν] 0) a * (g y)⁻¹ s b * T2a g κ a b y = _
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hgH, hR]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem pd_up {x : Pt} (hx : x ∈ U) (κ : ℝ) (ν s e : Fin 4) :
    pd (up g (T2a g κ) ![ν] s) e x
      = κ⁻¹ * (1 / 2 * (cdH (Kx g x) (Hx g x) ν s e * scal g (ricci g) x
          + Hx g x ν s * pd (scal g (ricci g)) e x)
        - ∑ a, (cdH (Kx g x) (Hx g x) ν a e * Gmix g s a x + Hx g x ν a * pd (Gmix g s a) e x)) := by
  have hI := inv_d hU (C2_of_C3 hU hC3 hs hdet) hdet hx
  have hS := scal_d hU hC3 hs hdet hx
  have hGm := Gmix_d hU hC3 hs hdet hx
  have hev : up g (T2a g κ) ![ν] s =ᶠ[𝓝 x]
      fun y => κ⁻¹ * (1 / 2 * ((g y)⁻¹ ν s * scal g (ricci g) y) - ∑ a, (g y)⁻¹ ν a * Gmix g s a y) := by
    filter_upwards [hU.mem_nhds hx] with y hy using up_T2a hU hC3 hs hdet hy κ ν s
  have d0 : DifferentiableAt ℝ (fun y => (g y)⁻¹ ν s * scal g (ricci g) y) x := (hI ν s).fun_mul hS
  have d1 : DifferentiableAt ℝ (fun y => 1 / 2 * ((g y)⁻¹ ν s * scal g (ricci g) y)) x := d0.const_mul _
  have d2 : DifferentiableAt ℝ (fun y => ∑ a, (g y)⁻¹ ν a * Gmix g s a y) x :=
    DifferentiableAt.fun_sum fun a _ => (hI ν a).fun_mul (hGm s a)
  have hsum : pd (fun y => ∑ a, (g y)⁻¹ ν a * Gmix g s a y) e x
      = ∑ a, (cdH (Kx g x) (Hx g x) ν a e * Gmix g s a x + Hx g x ν a * pd (Gmix g s a) e x) := by
    rw [pd_sum fun a => (hI ν a).fun_mul (hGm s a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd_mul (hI ν a) (hGm s a), pd_inv_jet hU hC3 hs hdet hx]
    simp only [Hx]
    ring
  rw [pd_eq_of_eventuallyEq hev, pd_const_mul (d1.fun_sub d2), pd_sub d1 d2, pd_const_mul d0,
    pd_mul (hI ν s) hS, hsum, pd_inv_jet hU hC3 hs hdet hx]
  simp only [Hx]
  ring

theorem T2a_symm {y : Pt} (hy : y ∈ U) (κ : ℝ) (a b : Fin 4) : T2a g κ a b y = T2a g κ b a y := by
  simp only [T2a, hs y hy a b, ricci_symm hU hC3 hs hdet hy a b]

theorem T2a_d {y : Pt} (hy : y ∈ U) (κ : ℝ) (a b : Fin 4) : DifferentiableAt ℝ (T2a g κ a b) y := by
  have hG : DifferentiableAt ℝ (fun z => g z a b) y :=
    (C2at hU (C2_of_C3 hU hC3 hs hdet) hy a b).differentiableAt two_ne_zero
  show DifferentiableAt ℝ (fun z => (1 / 2 * g z a b * scal g (ricci g) z - ricci g a b z) / κ) y
  have h := (((differentiableAt_const (1 / 2 : ℝ)).fun_mul hG).fun_mul (scal_d hU hC3 hs hdet hy)).fun_sub
    (ricci_d hU hC3 hs hdet hy a b)
  have e : (fun z => (1 / 2 * g z a b * scal g (ricci g) z - ricci g a b z) / κ)
      = fun z => κ⁻¹ * (1 / 2 * g z a b * scal g (ricci g) z - ricci g a b z) :=
    funext fun z => div_eq_inv_mul _ _
  rw [e]
  exact h.const_mul κ⁻¹

/-! ### Where √−g = 1: R_im of (6) is G_im -/

set_option maxHeartbeats 1000000 in
theorem L16a_eq (h1 : ∀ y ∈ U, (g y).det = -1) {y : Pt} (hy : y ∈ U) (i m : Fin 4) :
    L16a g i m y = ricci g i m y := by
  have hneg : ∀ z ∈ U, (g z).det < 0 := fun z hz => by rw [h1 z hz]; norm_num
  have hC1 := C1_of_C3 hU hC3 hs hdet
  have htr : ∀ z ∈ U, ∀ ρ, ∑ l, chr g ρ l l z = 0 := by
    intro z hz ρ
    have h6 := eq6 U g hU hC1 hs hneg z hz ρ
    rw [Finset.sum_congr rfl fun l _ => chr_symm hU hs hz ρ l l, h6.1, h6.2.1, h6.2.2, pd_lgs_zero hU h1 hz ρ]
  have hS0 : S13b g i m y = 0 := by
    have e1 : ∑ l, pd (chr g i l l) m y = 0 := by
      rw [← pd_sum fun l => chr_d hU hC3 hs hdet hy i l l]
      have hev : (fun z => ∑ l, chr g i l l z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hU.mem_nhds hy] with z hz using htr z hz i
      rw [pd_eq_of_eventuallyEq hev, pd_const]
    have e2 : ∑ l, ∑ ρ, chr g i m ρ y * chr g ρ l l y = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun ρ _ => by rw [← Finset.mul_sum, htr y hy ρ, mul_zero]
    simp only [S13b, e1, e2, sub_zero]
  have hRL : L16a g i m y = R13a g i m y := by
    have hpd : ∀ α, pd (Γ g i m α) α y = -pd (chr g i m α) α y := fun α => pd_neg (chr g i m α) α
    simp only [L16a, R13a, hpd, Γ, Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ρ _ => by
      rw [chr_symm hU hs hy m ρ l]
      ring
  rw [hRL, (eq12_13 U g hU (C2_of_C3 hU hC3 hs hdet) hs hdet y hy i m).1,
    (eq12_13 U g hU (C2_of_C3 hU hC3 hs hdet) hs hdet y hy i m).2, hS0, add_zero]

theorem T6_eq (h1 : ∀ y ∈ U, (g y).det = -1) {y : Pt} (hy : y ∈ U) (κ : ℝ) (i m : Fin 4) :
    T6 g κ i m y = T2a g κ i m y := by
  have hL := fun a b => L16a_eq hU hC3 hs hdet h1 hy a b
  simp only [T6, T2a, scal, hL]

end Field3

/-! ## The energy law -/

theorem div2a : Div2a := by
  intro U g hU hC3 hs hdet κ hκ x hx μ
  have h := div_alg' (K := Kx g x) (H := Hx g x) (Y := fun s a => Gmix g s a x)
    (dY := fun s a e => pd (Gmix g s a) e x) (Gs := scal g (ricci g) x)
    (dGs := fun e => pd (scal g (ricci g)) e x) (c := κ⁻¹)
    (W := fun ν s => up g (T2a g κ) ![ν] s x) (dW := fun ν s e => pd (up g (T2a g κ) ![ν] s) e x)
    (fun ν s => up_T2a hU hC3 hs hdet hx κ ν s) (fun ν s e => pd_up hU hC3 hs hdet hx κ ν s e) μ
  have hz : ∑ a, Hx g x μ a * (1 / 2 * pd (scal g (ricci g)) a x
      - cN (Kx g x) (fun s a => Gmix g s a x) (fun s a e => pd (Gmix g s a) e x) a) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [mixed_bianchi hU hC3 hs hdet hx a, mul_zero]
  rw [div5_up]
  rw [hz, mul_zero] at h
  exact h

theorem eq7_of_6 : Eq7_of_6 := by
  intro U g hU hC3 hs hdet1 κ hκ x hx σ
  have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => by rw [hdet1 y hy]; norm_num
  have h7 := (eq7_7a U g hU (C1_of_C3 hU hC3 hs hdet) hs hdet1 (T2a g κ)
    (fun y hy a b => T2a_symm hU hC3 hs hdet hy κ a b) (fun y hy a b => T2a_d hU hC3 hs hdet hy κ a b)
    x hx).2.1.mp (div2a U g hU hC3 hs hdet κ hκ x hx) σ
  have hTm : ∀ l, Tmix g (T6 g κ) l σ =ᶠ[𝓝 x] Tmix g (T2a g κ) l σ := fun l => by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [Tmix, T6_eq hU hC3 hs hdet hdet1 hy κ]
  rw [Finset.sum_congr rfl fun l _ => pd_eq_of_eventuallyEq (hTm l) l]
  simp only [T6_eq hU hC3 hs hdet hdet1 hx κ]
  exact h7

end Einstein1915.Nov25
