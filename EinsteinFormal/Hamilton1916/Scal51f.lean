import EinsteinFormal.Hamilton1916.Field51f

/-!
# The scalar of the Riemann tensor as `Glin a r`, leg 51f

`gsc_glin`: `c · Gsc + d` is `Σ a^{στ}_{μν} g^{μν}_στ + r` with `a^{στ}_{μν} = c (δ^τ_μ δ^σ_ν − g^{στ} g_{νμ})`.
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset Filter Topology
open Einstein1915.Nov4 Einstein1915.Nov11
open Einstein1916.Grundlage (gup flatMetric gup_apply B44 B44_eq_ricci)
open Einstein1918.Energiesatz (gupd)

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}

/-- The derivatives of the g_μν from those of the g^{μν}. -/
theorem lower_jets (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) :
    (∀ c i j, pd (fun z => g z i j) c x = jdH (g x) (gupd g x) c i j) ∧
    ∀ c d i j, pd2 (fun z => g z i j) c d x = jddH (g x) (gupd g x) (jetUU (fun z => gup (g z)) x) c d i j := by
  have hd : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hg.2.2.2 y hy).ne
  have hi : ∀ y ∈ U, gup (g y) = (g y)⁻¹ := fun y hy => gup_inv' _ (hg.2.2.1 y hy)
  have hM : ∀ y ∈ U, (gup (g y))⁻¹ = g y := fun y hy => by
    rw [hi y hy]; exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 (hd y hy))
  have hMd : ∀ y ∈ U, (gup (g y)).det ≠ 0 := fun y hy => by
    rw [hi y hy, det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (hd y hy)
  have hMc : ∀ i j, ContDiffOn ℝ 2 (fun y => gup (g y) i j) U := fun i j y hy =>
    (Einstein1916.Grundlage.gup_C2 hg.1 hg.2.1 hd hy i j).contDiffWithinAt
  have hev : ∀ i j, ∀ y ∈ U, (fun z => g z i j) =ᶠ[𝓝 y] fun z => (gup (g z))⁻¹ i j := fun i j y hy =>
    eventually_of_mem (hg.1.mem_nhds hy) fun z hz => by simp only [hM z hz]
  constructor
  · intro c i j
    rw [pd_eq_of_eventuallyEq (hev i j x hx), pd_inv_j (g := fun z => gup (g z)) hg.1 hMc hMd hx, hM x hx]; rfl
  · intro c d i j
    have h2 : pd (fun z => g z i j) c =ᶠ[𝓝 x] pd (fun z => (gup (g z))⁻¹ i j) c :=
      eventually_of_mem (hg.1.mem_nhds hx) fun z hz => pd_eq_of_eventuallyEq (hev i j z hz) c
    rw [pd2, pd_eq_of_eventuallyEq h2]
    have := pd2_inv_j (g := fun z => gup (g z)) hg.1 hMc hMd hx c d i j
    rw [pd2, hM x hx] at this
    rw [this]; rfl

/-- The coefficients of the g^{μν}_στ in the scalar. -/
noncomputable def a0 (G : Matrix (Fin 4) (Fin 4) ℝ) (σ τ μ ν : Fin 4) : ℝ :=
  (if μ = τ then (if ν = σ then 1 else 0) else 0) - G σ τ * G⁻¹ ν μ

/-- The part without the g^{μν}_στ. -/
noncomputable def r0 (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * (1 / 2 * (jddH G⁻¹ D 0 k l i m + jddH G⁻¹ D 0 i m k l - jddH G⁻¹ D 0 k m i l
    - jddH G⁻¹ D 0 l i m k) + ∑ ρ, ∑ σ, G ρ σ * (jbr (jdH G⁻¹ D) i m ρ * jbr (jdH G⁻¹ D) k l σ
      - jbr (jdH G⁻¹ D) i l ρ * jbr (jdH G⁻¹ D) k m σ))

theorem jddH_split (H : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c d α β : Fin 4) : jddH H D S c d α β = jddH H D 0 c d α β - (H * Matrix.of (S c d) * H) α β := by
  have : (H * Matrix.of (S c d) * H) α β = ∑ ρ, ∑ σ, H α ρ * S c d ρ σ * H σ β := by
    simp only [Matrix.mul_apply, of_apply, sum_mul]; exact sum_comm
  rw [this]
  simp only [jddH, Pi.zero_apply, mul_zero, zero_mul, add_zero]
  rw [← neg_add', ← sum_add_distrib]
  refine congrArg Neg.neg (sum_congr rfl fun ρ _ => ?_)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun σ _ => by ring

theorem contract {G H : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.transpose = G) (h1 : G * H = 1) (h2 : H * G = 1)
    (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (N : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (hN : ∀ c d, N c d = H * Matrix.of (S c d) * H) :
    ∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * (1 / 2 * (N k l i m + N i m k l - N k m i l - N l i m k))
      = ∑ σ, ∑ τ, G σ τ * ∑ μ, ∑ ν, H ν μ * S σ τ μ ν - ∑ σ, ∑ τ, S σ τ τ σ := by
  have tr : ∀ c d, ∑ i, ∑ m, G i m * N c d i m = ∑ μ, ∑ ν, H ν μ * S c d μ ν := fun c d => by
    have a : ∑ i, ∑ m, G i m * N c d i m = (G.transpose * N c d).trace := by
      simp only [trace, Matrix.diag, Matrix.mul_apply, transpose_apply]; exact sum_comm
    have b : ∑ μ, ∑ ν, H ν μ * S c d μ ν = (Matrix.of (S c d) * H).trace := by
      simp only [trace, Matrix.diag, Matrix.mul_apply, of_apply]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    rw [a, b, hG, hN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, one_mul]
  have sw : ∀ c d, G * N c d * G = Matrix.of (S c d) := fun c d => by
    rw [hN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, one_mul, Matrix.mul_assoc, h2, mul_one]
  have hGs : ∀ i j, G i j = G j i := fun i j => congrFun (congrFun hG j) i
  have t1 : ∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * N k l i m = ∑ σ, ∑ τ, G σ τ * ∑ μ, ∑ ν, H ν μ * S σ τ μ ν := by
    simp only [← tr, mul_sum]
    rw [sum4_rot, sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun m _ => by ring
  have t2 : ∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * N i m k l = ∑ σ, ∑ τ, G σ τ * ∑ μ, ∑ ν, H ν μ * S σ τ μ ν := by simp only [tr]
  have t3 : ∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * N k m i l = ∑ σ, ∑ τ, S σ τ τ σ := by
    have : ∀ k m, S k m m k = ∑ i, ∑ l, G i m * (G k l * N k m i l) := fun k m => by
      have := congrFun (congrFun (sw k m) m) k
      rw [of_apply] at this; rw [← this]
      simp only [Matrix.mul_apply, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [hGs m i, hGs l k]; ring
    simp only [this, mul_sum]
    rw [sum_congr rfl fun i _ => sum_congr rfl fun m _ => rfl]
    calc _ = ∑ m, ∑ i, ∑ k, ∑ l, G i m * (G k l * N k m i l) := sum_comm
      _ = ∑ m, ∑ k, ∑ i, ∑ l, G i m * (G k l * N k m i l) := sum_congr rfl fun m _ => sum_comm
      _ = _ := sum_comm
  have t4 : ∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * N l i m k = ∑ σ, ∑ τ, S σ τ τ σ := by
    have : ∀ l i, S l i i l = ∑ m, ∑ k, G i m * (G k l * N l i m k) := fun l i => by
      have := congrFun (congrFun (sw l i) i) l
      rw [of_apply] at this; rw [← this]
      simp only [Matrix.mul_apply, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring
    simp only [this, mul_sum]
    calc _ = ∑ i, ∑ l, ∑ m, ∑ k, G i m * (G k l * N l i m k) := sum_congr rfl fun i _ => by
            rw [sum_congr rfl fun m _ => sum_comm, sum_comm]
      _ = _ := sum_comm
  have e : ∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * (1 / 2 * (N k l i m + N i m k l - N k m i l - N l i m k))
      = 1 / 2 * (∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * N k l i m + ∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * N i m k l
        - ∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * N k m i l - ∑ i, ∑ m, G i m * ∑ k, ∑ l, G k l * N l i m k) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [e, t1, t2, t3, t4]; ring

theorem gsc_glin1 (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) : Glin a0 r0 g x = Gsc g x := by
  have hd : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hg.2.2.2 y hy).ne
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.2 (hd x hx)
  have hi := gup_inv' _ (hg.2.2.1 x hx)
  have hM : (gup (g x))⁻¹ = g x := by rw [hi]; exact nonsing_inv_nonsing_inv _ hu
  have hgs : (g x).transpose = g x := by ext i j; exact hg.2.2.1 x hx j i
  obtain ⟨j1, j2⟩ := lower_jets hg hx
  have hb : ∀ i j k, br g i j k x = jbr (jdH (g x) (gupd g x)) i j k := fun i j k => by simp only [br, jbr, j1]
  set S := jetUU (fun z => gup (g z)) x with hS
  have hc := contract (G := gup (g x)) (H := g x) (by rw [hi, transpose_nonsing_inv, hgs]) (by rw [hi]; exact nonsing_inv_mul _ hu)
    (by rw [hi]; exact mul_nonsing_inv _ hu) S _ fun c d => rfl
  have hL : Gsc g x = r0 (gup (g x)) (gupd g x) - ∑ i, ∑ m, gup (g x) i m * ∑ k, ∑ l, gup (g x) k l * (1 / 2 *
      ((g x * Matrix.of (S k l) * g x) i m + (g x * Matrix.of (S i m) * g x) k l - (g x * Matrix.of (S k m) * g x) i l
        - (g x * Matrix.of (S l i) * g x) m k)) := by
    simp only [Gsc, B44_eq_ricci hg.1 hg.2.1 hg.2.2.1 hd hx, ricci, riem, ← hi, hb, j2, r0, hM]
    simp only [← sum_sub_distrib, ← mul_sub]
    refine sum_congr rfl fun i _ => sum_congr rfl fun m _ => ?_
    refine congrArg _ (sum_congr rfl fun k _ => sum_congr rfl fun l _ => congrArg _ ?_)
    rw [jddH_split _ _ S k l, jddH_split _ _ S i m, jddH_split _ _ S k m, jddH_split _ _ S l i]; ring
  rw [hL, hc, Glin, ← hS]
  have : ∑ σ, ∑ τ, ∑ μ, ∑ ν, a0 (gup (g x)) σ τ μ ν * S σ τ μ ν
      = ∑ σ, ∑ τ, S σ τ τ σ - ∑ σ, ∑ τ, gup (g x) σ τ * ∑ μ, ∑ ν, g x ν μ * S σ τ μ ν := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun τ _ => ?_
    simp only [a0, hM, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_sum, sum_ite_irrel, sum_const_zero, sum_ite_eq',
      mem_univ, ite_true, mul_assoc]
  rw [this]; ring

theorem gsc_glin (c d : ℝ) (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) :
    Glin (fun G σ τ μ ν => c * a0 G σ τ μ ν) (fun G D => c * r0 G D + d) g x = c * Gsc g x + d := by
  rw [← gsc_glin1 hg hx]
  simp only [Glin, mul_add, mul_sum, mul_assoc, add_assoc]

end Einstein1916.Hamilton
