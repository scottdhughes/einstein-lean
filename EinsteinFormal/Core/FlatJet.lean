import EinsteinFormal.Core.ChartAlgebra

/-!
# Functions that vanish to a given order at a point, and Taylor polynomials

`Flat k f x`: all partial derivatives of `f` of order less than `k` vanish at `x` (the function itself has order 0). Rules for sums, products,
compositions; `flat_pev_iff` for a polynomial in `y − x`; `exists_taylor`: a function of class `Cⁿ` at `x` has a polynomial `p` with
`f(y) − p(y − x)` flat of order `n + 1`.
-/

namespace EinsteinCore.Jet

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∂f/∂xₐ` at `x`. -/
noncomputable def dd (f : (ι → ℝ) → ℝ) (a : ι) (x : ι → ℝ) : ℝ := fderiv ℝ f x (Pi.single a 1)

/-- All partial derivatives of `f` of order less than `k` vanish at `x`. -/
def Flat : ℕ → ((ι → ℝ) → ℝ) → (ι → ℝ) → Prop
  | 0, _, _ => True
  | k + 1, f, x => f x = 0 ∧ ∀ a, Flat k (dd f a) x

variable {f h : (ι → ℝ) → ℝ} {x : ι → ℝ}

omit [Fintype ι] in
theorem Flat.zero_at {k : ℕ} (hf : Flat k f x) (hk : 0 < k) : f x = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact hf.1

omit [Fintype ι] in
theorem Flat.mono : ∀ {j k : ℕ} {f : (ι → ℝ) → ℝ}, j ≤ k → Flat k f x → Flat j f x
  | 0, _, _, _, _ => trivial
  | j + 1, 0, _, hj, _ => absurd hj (by omega)
  | j + 1, k + 1, _, hj, hf => ⟨hf.1, fun a => Flat.mono (Nat.le_of_succ_le_succ hj) (hf.2 a)⟩

omit [Fintype ι] in
theorem dd_congr (e : f =ᶠ[𝓝 x] h) (a : ι) : dd f a =ᶠ[𝓝 x] dd h a := by
  filter_upwards [e.eventually_nhds] with z hz
  rw [dd, dd, Filter.EventuallyEq.fderiv_eq hz]

omit [Fintype ι] in
theorem Flat.congr : ∀ {k : ℕ} {f h : (ι → ℝ) → ℝ}, f =ᶠ[𝓝 x] h → Flat k f x → Flat k h x
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, e, hf => ⟨e.self_of_nhds ▸ hf.1, fun a => Flat.congr (dd_congr e a) (hf.2 a)⟩

theorem contDiffAt_dd {n : ℕ} (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) (a : ι) : ContDiffAt ℝ n (dd f a) x :=
  (hf.fderiv_right (m := n) (by push_cast; exact le_rfl)).clm_apply contDiffAt_const

omit [DecidableEq ι] in
theorem ev_diff {n : ℕ} (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z := by
  filter_upwards [hf.eventually (by simp)] with z hz using hz.differentiableAt (by simp)

theorem Flat.add : ∀ {k n : ℕ} {f h : (ι → ℝ) → ℝ}, k ≤ n + 1 → ContDiffAt ℝ n f x → ContDiffAt ℝ n h x → Flat k f x → Flat k h x →
    Flat k (fun z => f z + h z) x
  | 0, _, _, _, _, _, _, _, _ => trivial
  | 1, _, _, _, _, _, _, hf, hh => ⟨by beta_reduce; rw [hf.1, hh.1, add_zero], fun _ => trivial⟩
  | k + 2, 0, _, _, hk, _, _, _, _ => absurd hk (by omega)
  | k + 2, n + 1, f, h, hk, cf, ch, hf, hh => by
    refine ⟨by beta_reduce; rw [hf.1, hh.1, add_zero], fun a => ?_⟩
    refine Flat.congr ?_ (Flat.add (Nat.le_of_succ_le_succ hk) (contDiffAt_dd cf a) (contDiffAt_dd ch a) (hf.2 a) (hh.2 a))
    filter_upwards [ev_diff cf, ev_diff ch] with z z1 z2
    simp only [dd]; rw [fderiv_fun_add z1 z2]; rfl

theorem Flat.mul : ∀ {k n a b : ℕ} {f h : (ι → ℝ) → ℝ}, k ≤ a + b → k ≤ n + 1 → ContDiffAt ℝ n f x → ContDiffAt ℝ n h x → Flat a f x →
    Flat b h x → Flat k (fun z => f z * h z) x
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | k + 1, n, a, b, f, h, hab, hk, cf, ch, hf, hh => by
    refine ⟨?_, fun c => ?_⟩
    · beta_reduce
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [hh.zero_at (by omega), mul_zero]
      · rw [hf.zero_at h0, zero_mul]
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; trivial
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have hf' : Flat (a - 1) (dd f c) x := by
        rcases a with _ | a
        · trivial
        · exact hf.2 c
      have hh' : Flat (b - 1) (dd h c) x := by
        rcases b with _ | b
        · trivial
        · exact hh.2 c
      have cf' : ContDiffAt ℝ n f x := cf.of_le (by exact_mod_cast Nat.le_succ n)
      have ch' : ContDiffAt ℝ n h x := ch.of_le (by exact_mod_cast Nat.le_succ n)
      refine Flat.congr ?_ (Flat.add (n := n) (by omega) (cf'.mul (contDiffAt_dd ch c)) (ch'.mul (contDiffAt_dd cf c))
        (Flat.mul (k := k) (by omega) (by omega) cf' (contDiffAt_dd ch c) hf hh')
        (Flat.mul (k := k) (by omega) (by omega) ch' (contDiffAt_dd cf c) hh hf'))
      filter_upwards [ev_diff cf, ev_diff ch] with z z1 z2
      simp only [dd]; rw [fderiv_fun_mul z1 z2]; rfl

/-- A flat factor and a factor of class `Cⁿ`. -/
theorem Flat.mul_left {k n : ℕ} (hk : k ≤ n + 1) (cf : ContDiffAt ℝ n f x) (ch : ContDiffAt ℝ n h x) (hh : Flat k h x) :
    Flat k (fun z => f z * h z) x := Flat.mul (a := 0) (b := k) (by omega) hk cf ch trivial hh

omit [Fintype ι] in
theorem flat_zero : ∀ k : ℕ, Flat k (fun _ : ι → ℝ => (0 : ℝ)) x
  | 0 => trivial
  | k + 1 => ⟨rfl, fun a => by
      have : dd (fun _ : ι → ℝ => (0 : ℝ)) a = fun _ => 0 := by funext z; simp [dd]
      rw [this]; exact flat_zero k⟩

theorem Flat.neg {k n : ℕ} (hk : k ≤ n + 1) (cf : ContDiffAt ℝ n f x) (hf : Flat k f x) : Flat k (fun z => -f z) x := by
  have := Flat.mul_left (f := fun _ => (-1 : ℝ)) hk contDiffAt_const cf hf
  simpa using this

theorem Flat.sub {k n : ℕ} (hk : k ≤ n + 1) (cf : ContDiffAt ℝ n f x) (ch : ContDiffAt ℝ n h x) (hf : Flat k f x) (hh : Flat k h x) :
    Flat k (fun z => f z - h z) x := by
  simpa [sub_eq_add_neg] using hf.add hk cf ch.neg (hh.neg hk ch)

theorem Flat.sum {κ : Type*} {k n : ℕ} (hk : k ≤ n + 1) (s : Finset κ) {F : κ → (ι → ℝ) → ℝ} (cF : ∀ j ∈ s, ContDiffAt ℝ n (F j) x)
    (hF : ∀ j ∈ s, Flat k (F j) x) : Flat k (fun z => ∑ j ∈ s, F j z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using flat_zero k
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (hF j (mem_insert_self j s)).add hk (cF j (mem_insert_self j s)) (ContDiffAt.sum fun i hi => cF i (mem_insert_of_mem hi))
      (ih (fun i hi => cF i (mem_insert_of_mem hi)) fun i hi => hF i (mem_insert_of_mem hi))

theorem sum_single (v : ι → ℝ) : ∑ a, v a • (Pi.single a (1 : ℝ) : ι → ℝ) = v := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

theorem dd_comp {φ : (ι → ℝ) → ι → ℝ} (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f (φ x)) (c : ι) :
    dd (fun z => f (φ z)) c x = ∑ a, dd f a (φ x) * dd (fun z => φ z a) c x := by
  have h1 : fderiv ℝ (fun z => f (φ z)) x = (fderiv ℝ f (φ x)).comp (fderiv ℝ φ x) := fderiv_comp x hf hφ
  have h2 : ∀ a, dd (fun z => φ z a) c x = fderiv ℝ φ x (Pi.single c 1) a := fun a => by
    rw [dd, fderiv_apply hφ a]; rfl
  rw [dd, h1, ContinuousLinearMap.comp_apply, ← sum_single (fderiv ℝ φ x (Pi.single c 1)), map_sum]
  exact sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, h2, mul_comm]; rfl

/-- Composition with a map of class `Cⁿ`. -/
theorem Flat.comp : ∀ {k n : ℕ} {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → ι → ℝ}, k ≤ n + 1 → (∀ a, ContDiffAt ℝ n (fun z => φ z a) x) →
    ContDiffAt ℝ n f (φ x) → Flat k f (φ x) → Flat k (fun z => f (φ z)) x
  | 0, _, _, _, _, _, _, _ => trivial
  | 1, _, _, _, _, _, _, hf => ⟨hf.1, fun _ => trivial⟩
  | k + 2, 0, _, _, hk, _, _, _ => absurd hk (by omega)
  | k + 2, n + 1, f, φ, hk, cφ, cf, hf => by
    refine ⟨hf.1, fun c => ?_⟩
    have cφ' : ∀ a, ContDiffAt ℝ n (fun z => φ z a) x := fun a => (cφ a).of_le (by exact_mod_cast Nat.le_succ n)
    have cφp : ContDiffAt ℝ (n + 1 : ℕ) φ x := contDiffAt_pi.2 cφ
    have c1 : ∀ a, ContDiffAt ℝ n (fun z => dd f a (φ z)) x := fun a =>
      (contDiffAt_dd cf a).comp x (contDiffAt_pi.2 cφ')
    refine Flat.congr ?_ (Flat.sum (k := k + 1) (n := n) (by omega) univ (fun a _ => (contDiffAt_dd (cφ a) c).mul (c1 a)) fun a _ =>
      Flat.mul_left (by omega) (contDiffAt_dd (cφ a) c) (c1 a) (Flat.comp (by omega) cφ' (contDiffAt_dd cf a) (hf.2 a)))
    filter_upwards [cφp.eventually (by simp), cφp.continuousAt.eventually (ev_diff cf)] with z z1 z2
    rw [dd_comp (z1.differentiableAt (by simp)) z2 c]
    exact sum_congr rfl fun a _ => mul_comm _ _

/-- A function of class `Cⁿ` of a function that is constant to some order. -/
theorem Flat.postcomp {k n : ℕ} {u : (ι → ℝ) → ℝ} {L : ℝ → ℝ} (hk : k ≤ n + 1) (cu : ContDiffAt ℝ n u x) (cL : ContDiffAt ℝ n L (u x))
    (hu : Flat k (fun z => u z - u x) x) : Flat k (fun z => L (u z) - L (u x)) x := by
  rcases k with _ | _ | k
  · trivial
  · exact ⟨sub_self _, fun _ => trivial⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  refine ⟨sub_self _, fun c => ?_⟩
  have cL' : ContDiffAt ℝ n (deriv L) (u x) :=
    (cL.fderiv_right (m := n) (by push_cast; exact le_rfl)).clm_apply contDiffAt_const
  have cu' : ContDiffAt ℝ n u x := cu.of_le (by exact_mod_cast Nat.le_succ n)
  have cs : ContDiffAt ℝ (n + 1 : ℕ) (fun z => u z - u x) x := cu.sub contDiffAt_const
  refine Flat.congr ?_ (Flat.mul_left (k := k + 1) (n := n) (by omega) (cL'.comp x cu') (contDiffAt_dd cs c) (hu.2 c))
  filter_upwards [ev_diff cu, cu.continuousAt.eventually (cL.eventually (by simp))] with z z1 z2
  have h1 := (z2.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z z1.hasFDerivAt
  show deriv L (u z) * dd (fun z => u z - u x) c z = _
  simp only [dd]
  rw [fderiv_sub_const, fderiv_sub_const, show (fun z => L (u z)) = L ∘ u from rfl, h1.fderiv]; rfl

/-! ## Polynomials in `y − x` -/

open MvPolynomial (pderiv X C homogeneousComponent)
open EinsteinCore.Wave (ordI mem_ordI)

/-- `p(y − x)`. -/
noncomputable def pev (p : MvPolynomial ι ℝ) (x y : ι → ℝ) : ℝ := MvPolynomial.eval (fun i => y i - x i) p

omit [DecidableEq ι] in
theorem pev_contDiff (p : MvPolynomial ι ℝ) (x : ι → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (pev p x) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : pev (C a : MvPolynomial ι ℝ) x = fun _ => a := by funext z; simp [pev]
    rw [this]; exact contDiff_const
  | add p r hp hr =>
    have : pev (p + r) x = fun z => pev p x z + pev r x z := by funext z; simp [pev]
    rw [this]; exact hp.add hr
  | mul_X p i hp =>
    have h1 : pev (p * X i) x = fun z => pev p x z * (z i - x i) := by funext z; simp [pev]
    have h2 : ContDiff ℝ n (fun z : ι → ℝ => z i - x i) := by fun_prop
    rw [h1]; exact hp.mul h2

theorem dd_pev (p : MvPolynomial ι ℝ) (x : ι → ℝ) (a : ι) : dd (pev p x) a = pev (pderiv a p) x := by
  funext y
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : pev (C c : MvPolynomial ι ℝ) x = fun _ => c := by funext z; simp [pev]
    rw [this]; simp [dd, pev]
  | add p r hp hr =>
    have : pev (p + r) x = fun z => pev p x z + pev r x z := by funext z; simp [pev]
    have e : dd (pev (p + r) x) a y = dd (pev p x) a y + dd (pev r x) a y := by
      rw [this]; simp only [dd]
      rw [fderiv_fun_add ((pev_contDiff p x (n := 1)).differentiable (by norm_num) y)
        ((pev_contDiff r x (n := 1)).differentiable (by norm_num) y)]; rfl
    rw [e, hp, hr]; simp [pev]
  | mul_X p i hp =>
    have h1 : pev (p * X i) x = fun z => pev p x z * (z i - x i) := by funext z; simp [pev]
    have h2 : HasFDerivAt (fun z : ι → ℝ => z i - x i) (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) y := by
      simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt (x := y)).sub_const (x i)
    have h3 := ((pev_contDiff p x (n := 1)).differentiable (by norm_num) y).hasFDerivAt.fun_mul h2
    have e : dd (pev (p * X i) x) a y = pev p x y * (if i = a then 1 else 0) + (y i - x i) * dd (pev p x) a y := by
      rw [h1, dd, h3.fderiv]; simp [dd, Pi.single_apply]
    rw [e, hp]
    simp only [pev, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul, MvPolynomial.eval_X, eq_comm]
    split_ifs <;> simp <;> ring

omit [Fintype ι] [DecidableEq ι] in
theorem pev_self (p : MvPolynomial ι ℝ) (x : ι → ℝ) : pev p x x = p.coeff 0 := by
  have : (fun i => x i - x i) = (0 : ι → ℝ) := by funext i; simp
  rw [pev, this, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

/-- `p(y − x)` is flat of order `k` at `x` just where `p` has no terms of degree less than `k`. -/
theorem flat_pev_iff : ∀ {k : ℕ} {p : MvPolynomial ι ℝ}, Flat k (pev p x) x ↔ p ∈ ordI ι ℝ k
  | 0, p => ⟨fun _ m hm => absurd hm (by omega), fun _ => trivial⟩
  | k + 1, p => by
    constructor
    · intro hf m hm
      rcases Nat.eq_zero_or_pos m.degree with h0 | h0
      · rw [(Finsupp.degree_eq_zero_iff m).1 h0, ← pev_self p x]; exact hf.1
      · obtain ⟨a, ha⟩ : ∃ a, m a ≠ 0 := by
          by_contra h
          push Not at h
          have : m = 0 := Finsupp.ext h
          rw [this] at h0; simp at h0
        have h1 := hf.2 a
        rw [dd_pev, flat_pev_iff] at h1
        have h2 : m - Finsupp.single a 1 + Finsupp.single a 1 = m :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))
        have h3 := congrArg Finsupp.degree h2
        rw [map_add Finsupp.degree, Finsupp.degree_single] at h3
        have h4 := h1 (m - Finsupp.single a 1) (by omega)
        rw [MvPolynomial.coeff_pderiv, h2] at h4
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact h5
        · exact absurd h5 (by positivity)
    · intro hp
      refine ⟨by rw [pev_self]; exact hp 0 (by simp), fun a => ?_⟩
      rw [dd_pev, flat_pev_iff]
      exact EinsteinCore.Wave.pderiv_mem_ordI le_rfl hp a

/-! ## The Taylor polynomial -/

theorem dd_comm {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) (a b : ι) : dd (dd f a) b x = dd (dd f b) a x := by
  have hs : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h : ∀ c d : ι, dd (dd f c) d x = fderiv ℝ (fderiv ℝ f) x (Pi.single d 1) (Pi.single c 1) := fun c d => by
    show fderiv ℝ (fun z => fderiv ℝ f z (Pi.single c 1)) x (Pi.single d 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [h, h]; exact hs _ _

theorem dd_sub {f h : (ι → ℝ) → ℝ} {n : ℕ} (cf : ContDiffAt ℝ (n + 1 : ℕ) f x) (ch : ContDiffAt ℝ (n + 1 : ℕ) h x) (a : ι) :
    dd (fun z => f z - h z) a =ᶠ[𝓝 x] fun z => dd f a z - dd h a z := by
  filter_upwards [ev_diff cf, ev_diff ch] with z z1 z2
  simp only [dd]; rw [fderiv_fun_sub z1 z2]; rfl

/-- Compatible polynomials are the partial derivatives of one polynomial. -/
theorem exists_primitive {n : ℕ} (c : ℝ) (P : ι → MvPolynomial ι ℝ) (hP : ∀ a, ∀ m : ι →₀ ℕ, n < m.degree → (P a).coeff m = 0)
    (hc : ∀ a b, pderiv b (P a) = pderiv a (P b)) :
    ∃ p : MvPolynomial ι ℝ, p.coeff 0 = c ∧ (∀ m : ι →₀ ℕ, n + 1 < m.degree → p.coeff m = 0) ∧ ∀ b, pderiv b p = P b := by
  have hsum : ∀ b, ∑ d ∈ range (n + 1), homogeneousComponent d (P b) = P b := fun b => by
    ext m
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_homogeneousComponent]
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [hP b m (by rw [mem_range] at h; omega)]
  have hcd : ∀ d a b, pderiv b (homogeneousComponent d (P a)) = pderiv a (homogeneousComponent d (P b)) := fun d a b => by
    rcases d with _ | d
    · simp [MvPolynomial.homogeneousComponent_zero]
    · rw [← EinsteinCore.Wave.hc_pderiv, ← EinsteinCore.Wave.hc_pderiv, hc]
  refine ⟨C c + ∑ d ∈ range (n + 1), C (1 / ((d : ℝ) + 1)) * ∑ a, X a * homogeneousComponent d (P a), ?_, fun m hm => ?_, fun b => ?_⟩
  · have h0 : ∀ d a, (X a * homogeneousComponent d (P a) : MvPolynomial ι ℝ).coeff 0 = 0 := fun d a => by
      rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_X, zero_mul]
    simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, h0, sum_const_zero,
      mul_zero, add_zero]
    simp
  · have h1 : ∀ d ∈ range (n + 1), ∀ a, (X a * homogeneousComponent d (P a) : MvPolynomial ι ℝ).coeff m = 0 := fun d hd a => by
      rw [mem_range] at hd
      exact ((MvPolynomial.isHomogeneous_X ℝ a).mul (MvPolynomial.homogeneousComponent_isHomogeneous d (P a))).coeff_eq_zero (by omega)
    have hm0 : ¬ m = 0 := fun h => by rw [h] at hm; simp at hm
    simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
      ite_eq_right hm0, zero_add]
    exact sum_eq_zero fun d hd => by rw [sum_eq_zero fun a _ => h1 d hd a, mul_zero]
  · have h2 : ∀ d : ℕ, pderiv b (C (1 / ((d : ℝ) + 1)) * ∑ a, X a * homogeneousComponent d (P a)) = homogeneousComponent d (P b) := fun d => by
      have h3 : pderiv b (∑ a, X a * homogeneousComponent d (P a)) = C ((d : ℝ) + 1) * homogeneousComponent d (P b) := by
        have h4 := (MvPolynomial.homogeneousComponent_isHomogeneous d (P b)).sum_X_mul_pderiv
        have h5 : ∀ a, pderiv b (X a * homogeneousComponent d (P a))
            = X a * pderiv a (homogeneousComponent d (P b)) + (if a = b then homogeneousComponent d (P a) else 0) := fun a => by
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, hcd, Pi.single_apply]
          by_cases h : a = b
          · subst h; simp; ring
          · simp only [ite_eq_right h, zero_mul, zero_add, add_zero]
        rw [map_sum, sum_congr rfl fun a _ => h5 a, sum_add_distrib, h4, sum_ite_eq' univ b, ite_eq_left (mem_univ b), map_add, MvPolynomial.C_1,
          nsmul_eq_mul, add_mul, one_mul, map_natCast]
      rw [MvPolynomial.pderiv_C_mul, h3, ← mul_assoc, ← map_mul, one_div, inv_mul_cancel₀ (by positivity), MvPolynomial.C_1, one_mul]
    rw [map_add, MvPolynomial.pderiv_C, zero_add, map_sum, sum_congr rfl fun d _ => h2 d, hsum]

/-- A function of class `Cⁿ` at `x` has a polynomial `p` of degree at most `n` with `f(y) − p(y − x)` flat of order `n + 1` at `x`. -/
theorem exists_taylor : ∀ (n : ℕ) {f : (ι → ℝ) → ℝ}, ContDiffAt ℝ n f x → ∃ p : MvPolynomial ι ℝ,
    (∀ m : ι →₀ ℕ, n < m.degree → p.coeff m = 0) ∧ Flat (n + 1) (fun y => f y - pev p x y) x
  | 0, f, _ => ⟨C (f x), fun m hm => by
      have hm0 : ¬ m = 0 := fun h => by rw [h] at hm; simp at hm
      rw [MvPolynomial.coeff_C, ite_eq_right hm0], by simp [pev], fun _ => trivial⟩
  | n + 1, f, cf => by
    choose P hP hF using fun a => exists_taylor n (contDiffAt_dd cf a)
    have cp : ∀ (p : MvPolynomial ι ℝ) (k : ℕ), ContDiffAt ℝ k (pev p x) x := fun p k => (pev_contDiff p x).contDiffAt
    have hc : ∀ a b, pderiv b (P a) = pderiv a (P b) := fun a b => by
      ext m
      rcases Nat.lt_or_ge m.degree n with h | h
      · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        have g1 : ∀ a b, Flat (j + 1) (fun y => dd (dd f a) b y - pev (pderiv b (P a)) x y) x := fun a b => by
          have := (hF a).2 b
          refine Flat.congr ((dd_sub (contDiffAt_dd cf a) (cp (P a) (j + 1)) b).trans ?_) this
          exact Eventually.of_forall fun z => by simp only [dd_pev]
        have g2 : (dd (dd f a) b) =ᶠ[𝓝 x] dd (dd f b) a := by
          filter_upwards [cf.eventually (by simp)] with z hz
          exact dd_comm (hz.of_le (by exact_mod_cast (by omega : 2 ≤ j + 1 + 1))) a b
        have c2 : ∀ a b, ContDiffAt ℝ j (fun y => dd (dd f a) b y - pev (pderiv b (P a)) x y) x := fun a b =>
          (contDiffAt_dd (contDiffAt_dd cf a) b).sub (cp _ _)
        have g3 := (g1 b a).sub (k := j + 1) (n := j) le_rfl (c2 b a) (c2 a b) (g1 a b)
        have g4 : Flat (j + 1) (pev (pderiv b (P a) - pderiv a (P b)) x) x := by
          refine Flat.congr ?_ g3
          filter_upwards [g2] with z hz
          simp only [pev, map_sub] at hz ⊢; rw [hz]; ring
        have g5 := flat_pev_iff.1 g4 m h
        rw [AddMonoidAlgebra.coeff_sub, sub_apply] at g5; linarith
      · rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, hP a _ (by rw [map_add Finsupp.degree, Finsupp.degree_single]; omega),
          hP b _ (by rw [map_add Finsupp.degree, Finsupp.degree_single]; omega)]; ring
    obtain ⟨p, p0, p1, p2⟩ := exists_primitive (f x) P hP hc
    refine ⟨p, p1, by beta_reduce; rw [pev_self, p0, sub_self], fun b => Flat.congr ?_ (hF b)⟩
    refine ((dd_sub cf (cp p (n + 1)) b).trans ?_).symm
    exact Eventually.of_forall fun z => by simp only [dd_pev, p2]

end EinsteinCore.Jet
