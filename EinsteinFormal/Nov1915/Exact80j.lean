import EinsteinFormal.Nov1915.Proofs80i
import EinsteinFormal.Nov1915.Statements80j

/-!
# Proofs: metrics with the coordinates of `Chart m` for every m, leg 80j

If the given coordinates themselves meet the conditions, they are coordinates of `Chart m` (`chart_self`). This holds for the constant metric
and for `waveG`, whose determinant is −1 and whose Σ_μν g^{μν} Γ^α_μν is 0 everywhere.
-/

namespace Einstein1915.Nov25
open Einstein1915.Nov4 Einstein1915.Nov11 Einstein1916.Hamilton Filter Topology Set EinsteinCore.Jet

theorem gpull_self (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) : gpull g (fun z => z) = g := by
  funext y; rw [gpull, jac_id]; simp

theorem pdl_const (c : ℝ) : ∀ l : List (Fin 4), 1 ≤ l.length → ∀ y, pdl l (fun _ => c) y = 0 := by
  have h0 : ∀ (l : List (Fin 4)) (y : Pt), pdl l (fun _ => (0 : ℝ)) y = 0 := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => intro y; rw [pdl, show pd (fun _ : Pt => (0 : ℝ)) a = fun _ => 0 from funext fun z => by simp [pd]]; exact ih y
  intro l hl y
  cases l with
  | nil => simp at hl
  | cons a l => rw [pdl, show pd (fun _ : Pt => c) a = fun _ => 0 from funext fun z => by simp [pd]]; exact h0 l y

/-- The given coordinates as coordinates of `Chart m`. -/
theorem chart_self {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (h0 : g 0 = Matrix.diagonal ![-1, -1, -1, 1])
    (h1 : ∀ μ ν c, pd (fun y => g y μ ν) c 0 = 0) (h2 : ∀ y, (g y).det = -1) (h3 : ∀ α y, conG g α y = 0) (m : ℕ) : Chart m univ g 0 := by
  refine ⟨univ, fun z => z, 0, isOpen_univ, mem_univ _, rfl, mapsTo_univ _ _, injOn_id _,
    fun a => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).contDiff.contDiffOn,
    fun y _ => by rw [jac_id]; simp, by rw [gpull_self]; exact h0, by rw [gpull_self]; exact h1, fun l l1 _ => ?_, fun α l _ => ?_⟩
  · rw [gpull_self, show (fun y => (g y).det) = fun _ => -1 from funext h2]; exact pdl_const _ l l1 0
  · rw [gpull_self, show conG g α = fun _ => 0 from funext (h3 α)]
    cases l with
    | nil => rfl
    | cons a l => exact pdl_const 0 (a :: l) (by simp) 0

theorem chart_flat (m : ℕ) : Chart m univ (fun _ => Matrix.diagonal ![-1, -1, -1, 1]) 0 := by
  refine chart_self rfl (fun μ ν c => by simp [pd]) (fun y => by rw [Matrix.det_diagonal, Fin.prod_univ_four]; simp) (fun α y => ?_) m
  simp [conG, Γ, chr, br, pd]

/-! ## The plane wave -/

/-- (0, 0, 1, −1). -/
abbrev lw : Fin 4 → ℝ := ![0, 0, 1, -1]

theorem waveG_apply (x : Pt) (μ ν : Fin 4) :
    waveG x μ ν = Matrix.diagonal ![-1, -1, -1, 1] μ ν + (x 0 ^ 2 - x 1 ^ 2) * (lw μ * lw ν) := rfl

theorem wave_pd (a b c : Fin 4) (y : Pt) :
    pd (fun w => waveG w a b) c y = 2 * (y 0 * (if c = 0 then 1 else 0) - y 1 * (if c = 1 then 1 else 0)) * (lw a * lw b) := by
  have p : ∀ i : Fin 4, HasFDerivAt (fun w : Pt => w i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) y := fun i => hasFDerivAt_apply i y
  have h : HasFDerivAt (fun w : Pt => waveG w a b) _ y :=
    ((((p 0).pow 2).fun_sub ((p 1).pow 2)).mul_const (lw a * lw b)).const_add (Matrix.diagonal ![-1, -1, -1, 1] a b)
  rw [pd, h.fderiv]
  fin_cases c <;> simp <;> ring

/-- The inverse array of `waveG`. -/
noncomputable def waveI (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => Matrix.diagonal ![-1, -1, -1, 1] μ ν - (x 0 ^ 2 - x 1 ^ 2) * (![0, 0, 1, 1] μ * ![0, 0, 1, 1] ν)

theorem wave_inv (x : Pt) : (waveG x)⁻¹ = waveI x := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [waveG, waveI] <;> ring

theorem wave_det (x : Pt) : (waveG x).det = -1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, waveG, Fin.succAbove, Matrix.diagonal_apply]
  ring

theorem wave_conG (α : Fin 4) (y : Pt) : conG waveG α y = 0 := by
  simp only [conG, Γ, chr, br, wave_pd, wave_inv, Fin.sum_univ_four]
  fin_cases α <;> simp [waveI] <;> ring

theorem chartExact : ChartExact := by
  refine ⟨chart_flat, chart_self ?_ (fun μ ν c => ?_) wave_det wave_conG, ?_⟩
  · ext i j; rw [waveG_apply]; simp
  · rw [wave_pd]; simp
  · have h2 : ∀ a b c d, pd2 (fun w => waveG w a b) c d 0
        = 2 * ((if d = 0 then 1 else 0) * (if c = 0 then 1 else 0) - (if d = 1 then 1 else 0) * (if c = 1 then 1 else 0)) * (lw a * lw b) := fun a b c d => by
      have p : ∀ i : Fin 4, HasFDerivAt (fun w : Pt => w i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) 0 := fun i => hasFDerivAt_apply i 0
      rw [pd2, show pd (fun w => waveG w a b) c = _ from funext fun y => wave_pd a b c y]
      have h := ((((p 0).mul_const (if c = 0 then (1 : ℝ) else 0)).fun_sub
        ((p 1).mul_const (if c = 1 then (1 : ℝ) else 0))).const_mul 2).mul_const (lw a * lw b)
      rw [pd, h.fderiv]
      fin_cases c <;> fin_cases d <;> simp [mul_comm]
    have h1 : ∀ a b c, br waveG a b c 0 = 0 := fun a b c => by simp [br, wave_pd]
    simp only [riem, h2, h1]
    simp

end Einstein1915.Nov25
