import EinsteinFormal.Core.ChartAlgebra
import EinsteinFormal.Nov1915.Defs80h

/-!
# Definitions for leg 80i

Partial derivatives of any order (`pdl`), new coordinates in which √−g is constant and Σ_μν g^{μν} Γ^α_μν vanishes to a given order at a
point (`Chart`), and the arrays B^{μν} with the signature of diag(−1, −1, −1, 1) or of diag(1, 1, 1, −1) (`Sig`).
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11

/-- The derivative of f by the coordinates in the list, one after the other: `pdl [a, b, c] f` = ∂³f/∂x_a∂x_b∂x_c; `pdl [] f` = f. -/
noncomputable def pdl : List (Fin 4) → (Pt → ℝ) → Pt → ℝ
  | [], f => f
  | c :: l, f => pdl l (pd f c)

/-- There are new coordinates x' around x (x = φ(x') on an open V with values in U, φ one-to-one on V and of class C^{m+1} with
det ∂x/∂x' ≠ 0 on V, x = φ(y₀) with y₀ in V) in which at y₀: g'_μν = diag(−1, −1, −1, 1); all first derivatives of the g'_μν vanish; all
derivatives of det g' of the orders 1, …, m vanish; and Σ_μν g'^{μν} Γ'^α_μν vanishes with all its derivatives of the orders
1, …, m − 1. -/
def Chart (m : ℕ) (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) : Prop :=
  ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
    (∀ a, ContDiffOn ℝ (m + 1 : ℕ) (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
    gpull g φ y₀ = Matrix.diagonal ![-1, -1, -1, 1] ∧
    (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) ∧
    (∀ l : List (Fin 4), 1 ≤ l.length → l.length ≤ m → pdl l (fun y => (gpull g φ y).det) y₀ = 0) ∧
    ∀ α, ∀ l : List (Fin 4), l.length < m → pdl l (conG (gpull g φ) α) y₀ = 0

/-- For every metric (symmetric g_μν, det g < 0) of class C^m on an open U and every point x of U at which the g_μν have the signature of
diag(−1, −1, −1, 1): the coordinates of `Chart m` exist just where G = Σ_μν g^{μν} G_μν and all its first derivatives vanish at x. -/
def ChartIff (m : ℕ) : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ (m : ℕ) (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) → ∀ x ∈ U,
    (∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.det ≠ 0 ∧ g x = A.transpose * Matrix.diagonal ![-1, -1, -1, 1] * A) →
    (Chart m U g x ↔ scal g (ricci g) x = 0 ∧ ∀ c, pd (scal g (ricci g)) c x = 0)

/-- B = c P diag(−1, −1, −1, 1) Pᵀ with c ≠ 0 and det P ≠ 0: symmetric, of the signature of diag(−1, −1, −1, 1) for c > 0 and of
diag(1, 1, 1, −1) for c < 0. -/
def Sig (B : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (c : ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ), c ≠ 0 ∧ P.det ≠ 0 ∧ B = c • (P * Matrix.diagonal ![-1, -1, -1, 1] * P.transpose)

end Einstein1915.Nov25
