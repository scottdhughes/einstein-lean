import EinsteinFormal.Core.FlatJet

/-!
# Functions that agree to a given order at a point

`Cong n k F G x`: `F` and `G` are of class `Cⁿ` at `x` and `F − G` is flat of order `k` there (`Flat k`). For `k ≤ n + 1` the relation is kept by
sums, products and determinants, and a partial derivative leads from `(n + 1, k + 1)` to `(n, k)`.
-/

namespace EinsteinCore.Jet

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F` and `G` are of class `Cⁿ` at `x`, and all partial derivatives of `F − G` of order less than `k` vanish there. -/
def Cong (n k : ℕ) (F G : (ι → ℝ) → ℝ) (x : ι → ℝ) : Prop :=
  ContDiffAt ℝ n F x ∧ ContDiffAt ℝ n G x ∧ Flat k (fun z => F z - G z) x

variable {n k : ℕ} {F G F' G' : (ι → ℝ) → ℝ} {x : ι → ℝ}

omit [Fintype ι] in
theorem Cong.rfl' [Fintype ι] (h : ContDiffAt ℝ n F x) : Cong n k F F x := ⟨h, h, by simpa using flat_zero (x := x) k⟩

theorem Cong.add (hk : k ≤ n + 1) (h : Cong n k F G x) (h' : Cong n k F' G' x) : Cong n k (fun z => F z + F' z) (fun z => G z + G' z) x :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, by
    have := h.2.2.add hk (h.1.sub h.2.1) (h'.1.sub h'.2.1) h'.2.2
    refine this.congr (Eventually.of_forall fun z => ?_); beta_reduce; ring⟩

theorem Cong.mul (hk : k ≤ n + 1) (h : Cong n k F G x) (h' : Cong n k F' G' x) : Cong n k (fun z => F z * F' z) (fun z => G z * G' z) x :=
  ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, by
    have h1 := Flat.mul_left hk h.1 (h'.1.sub h'.2.1) h'.2.2
    have h2 := Flat.mul_left hk h'.2.1 (h.1.sub h.2.1) h.2.2
    refine (h1.add hk (h.1.mul (h'.1.sub h'.2.1)) (h'.2.1.mul (h.1.sub h.2.1)) h2).congr (Eventually.of_forall fun z => ?_)
    beta_reduce; ring⟩

theorem Cong.const (c : ℝ) : Cong n k (fun _ => c) (fun _ => c) x := Cong.rfl' contDiffAt_const

theorem Cong.smul (hk : k ≤ n + 1) (c : ℝ) (h : Cong n k F G x) : Cong n k (fun z => c * F z) (fun z => c * G z) x := (Cong.const c).mul hk h

theorem Cong.sub (hk : k ≤ n + 1) (h : Cong n k F G x) (h' : Cong n k F' G' x) : Cong n k (fun z => F z - F' z) (fun z => G z - G' z) x := by
  simpa [sub_eq_add_neg] using h.add hk (h'.smul hk (-1))

theorem Cong.sum (hk : k ≤ n + 1) {κ : Type*} (s : Finset κ) {P Q : κ → (ι → ℝ) → ℝ} (h : ∀ j ∈ s, Cong n k (P j) (Q j) x) :
    Cong n k (fun z => ∑ j ∈ s, P j z) (fun z => ∑ j ∈ s, Q j z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cong.const (n := n) (k := k) (x := x) 0
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self j s)).add hk (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Cong.prod (hk : k ≤ n + 1) {κ : Type*} (s : Finset κ) {P Q : κ → (ι → ℝ) → ℝ} (h : ∀ j ∈ s, Cong n k (P j) (Q j) x) :
    Cong n k (fun z => ∏ j ∈ s, P j z) (fun z => ∏ j ∈ s, Q j z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cong.const (n := n) (k := k) (x := x) 1
  | insert j s hj ih =>
    simp only [prod_insert hj]
    exact (h j (mem_insert_self j s)).mul hk (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Cong.det (hk : k ≤ n + 1) {κ : Type*} [Fintype κ] [DecidableEq κ] {P Q : (ι → ℝ) → Matrix κ κ ℝ}
    (h : ∀ i j, Cong n k (fun z => P z i j) (fun z => Q z i j) x) : Cong n k (fun z => (P z).det) (fun z => (Q z).det) x := by
  simp only [Matrix.det_apply']
  exact Cong.sum hk _ fun σ _ => (Cong.const _).mul hk (Cong.prod hk _ fun i _ => h _ _)

theorem Cong.dd (h : Cong (n + 1) (k + 1) F G x) (a : ι) : Cong n k (dd F a) (dd G a) x :=
  ⟨contDiffAt_dd h.1 a, contDiffAt_dd h.2.1 a, (h.2.2.2 a).congr (by
    filter_upwards [ev_diff h.1, ev_diff h.2.1] with z z1 z2
    simp only [EinsteinCore.Jet.dd]; rw [fderiv_fun_sub z1 z2]; rfl)⟩

theorem Cong.mono {n' k' : ℕ} (h : Cong n k F G x) (hn : n' ≤ n) (hk : k' ≤ k) : Cong n' k' F G x :=
  ⟨h.1.of_le (by exact_mod_cast hn), h.2.1.of_le (by exact_mod_cast hn), h.2.2.mono hk⟩

theorem Cong.flat (hk : k ≤ n + 1) (h : Cong n k F G x) (hF : Flat k F x) : Flat k G x :=
  (hF.sub hk h.1 (h.1.sub h.2.1) h.2.2).congr (Eventually.of_forall fun z => by ring)

theorem Cong.symm (hk : k ≤ n + 1) (h : Cong n k F G x) : Cong n k G F x :=
  ⟨h.2.1, h.1, (h.2.2.neg hk (h.1.sub h.2.1)).congr (Eventually.of_forall fun z => by beta_reduce; ring)⟩

theorem cong_of_flat (hF : ContDiffAt ℝ n F x) (h : Flat k F x) : Cong n k F (fun _ => 0) x := ⟨hF, contDiffAt_const, by simpa using h⟩

/-- The Taylor polynomial. -/
theorem exists_taylorCong (hF : ContDiffAt ℝ n F x) : ∃ p : MvPolynomial ι ℝ, Cong n (n + 1) F (pev p x) x := by
  obtain ⟨p, -, h⟩ := exists_taylor n hF
  exact ⟨p, hF, (pev_contDiff p x).contDiffAt, h⟩

end EinsteinCore.Jet
