import EinsteinFormal.Grundlage1916.Defs25

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 10

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 10 "Die Bildung von Tensoren durch Differentiation", pp. 792–795,
the displays as printed.

The layer is that of legs 21–25 and of the 4 November 1915 paper. A point is `Pt` (Lean's index 0, 1, 2, 3 for
Einstein's 1, 2, 3, 4); ∂/∂x_σ is `Einstein1915.Nov4.pd`, and `pd2 f a b` is ∂/∂x_b of ∂f/∂x_a; {μν, τ} is leg 25's
`chr23 g μ ν τ y` = g^{τα} [μν, α] of (23). A covariant four-vector field is `A : Pt → Fin 4 → ℝ` (`A z μ` = A_μ at
z), a covariant field of rank 2 is `A : Pt → Matrix (Fin 4) (Fin 4) ℝ`, of rank n `T : Pt → Tensor n` (leg 22).

* `grad φ y` is the four-vector (24), A_μ = ∂φ/∂x_μ at y.
* `A25 g φ y` is (25), ∂²φ/∂x_μ∂x_ν − {μν, τ} ∂φ/∂x_τ, with ∂²φ/∂x_μ∂x_ν taken as ∂/∂x_ν of ∂φ/∂x_μ (`pd2 φ μ ν`;
  the order does not matter where φ is C²).
* `ext1 g A y` is (26), the "Erweiterung" ∂A_μ/∂x_ν − {μν, τ} A_τ of a four-vector field, with the bracket as printed
  in (26), the derivative index second. `ext1b g A y` is ∂A_μ/∂x_ν − {νμ, τ} A_τ, the bracket in the order of (27) and
  of the two expressions before it (derivative index first).
* `ext2 g A y` is (27), ∂A_{μν}/∂x_σ − {σμ, τ} A_{τν} − {σν, τ} A_{μτ}.
* `extN g T y` is the Erweiterung of a covariant field of rank n ("die „Erweiterung“ eines kovarianten Tensors
  beliebigen Ranges", p. 794), formed after (27): for the tuple (i₁, …, iₙ, σ),
  ∂T_{i₁…iₙ}/∂x_σ − Σ_k {σ i_k, τ} T_{i₁…τ…iₙ}, τ at the place k. The derivative index is the last.
* `Smu ψ φ y` is S_μ of p. 793, Σ_k ψ^{(k)} ∂φ^{(k)}/∂x_μ, for four pairs of functions.
* `bend` is the change of coordinates x′₂ = x₂ + x₁² (the other coordinates unchanged), C^∞ both ways: the data of
  the control `EqHessNotTensor`.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 br)

/-- (24), p. 792, "A_μ = ∂φ/∂x_μ ein kovarianter Vierervektor ist (Gradient von φ)": the four derivatives of φ at y. -/
noncomputable def grad (φ : Pt → ℝ) (y : Pt) (μ : Fin 4) : ℝ := pd φ μ y

/-- (25), p. 793, "A_{μν} = ∂²φ/∂x_μ∂x_ν − {μν, τ} ∂φ/∂x_τ", at y, summed over τ. The second derivative is ∂/∂x_ν of
∂φ/∂x_μ. -/
noncomputable def A25 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → ℝ) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => pd2 φ μ ν y - ∑ τ, chr23 g μ ν τ y * pd φ τ y

/-- (26), p. 793, "A_{μν} = ∂A_μ/∂x_ν − {μν, τ} A_τ", the "Erweiterung" of the four-vector field A at y, the bracket
as printed. -/
noncomputable def ext1 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => pd (fun z => A z μ) ν y - ∑ τ, chr23 g μ ν τ y * A y τ

/-- (26) with the bracket in the order of p. 795, "∂A_μ/∂x_σ − {σμ, τ} A_τ" (the derivative index first in the
bracket): ∂A_μ/∂x_ν − {νμ, τ} A_τ. -/
noncomputable def ext1b (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => pd (fun z => A z μ) ν y - ∑ τ, chr23 g ν μ τ y * A y τ

/-- (27), p. 795, "A_{μνσ} = ∂A_{μν}/∂x_σ − {σμ, τ} A_{τν} − {σν, τ} A_{μτ}", the Erweiterung of the field A_{μν}
at y. -/
noncomputable def ext2 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt)
    (μ ν σ : Fin 4) : ℝ :=
  pd (fun z => A z μ ν) σ y - ∑ τ, chr23 g σ μ τ y * A y τ ν - ∑ τ, chr23 g σ ν τ y * A y μ τ

/-- p. 794, "die „Erweiterung“ eines kovarianten Tensors beliebigen Ranges", formed after (27): at the tuple
(i₁, …, iₙ, σ) (σ = `i (Fin.last n)`, the first n indices `Fin.init i`),
∂T_{i₁…iₙ}/∂x_σ − Σ_k {σ i_k, τ} T_{i₁…τ…iₙ}, with τ in place k. -/
noncomputable def extN {n : ℕ} (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Pt → Tensor n) (y : Pt) : Tensor (n + 1) :=
  fun i => pd (fun z => T z (Fin.init i)) (i (Fin.last n)) y
    - ∑ k : Fin n, ∑ τ, chr23 g (i (Fin.last n)) (i (Fin.castSucc k)) τ y * T y (Function.update (Fin.init i) k τ)

/-- S_μ of p. 793, "S_μ = ψ^{(1)} ∂φ^{(1)}/∂x_μ + · + · + ψ^{(4)} ∂φ^{(4)}/∂x_μ", at y; `ψ k`, `φ k` are ψ^{(k+1)},
φ^{(k+1)}. -/
noncomputable def Smu (ψ φ : Fin 4 → Pt → ℝ) (y : Pt) (μ : Fin 4) : ℝ := ∑ k, ψ k y * pd (φ k) μ y

/-- The change of coordinates x′₂ = x₂ + x₁², x′_ν = x_ν otherwise (Lean's indices 1 and 0), with inverse
x₂ = x′₂ − x′₁². -/
def bend : Pt ≃ Pt where
  toFun x := Function.update x 1 (x 1 + x 0 ^ 2)
  invFun x := Function.update x 1 (x 1 - x 0 ^ 2)
  left_inv x := by
    funext i
    by_cases h : i = 1
    · subst h; simp
    · simp [h]
  right_inv x := by
    funext i
    by_cases h : i = 1
    · subst h; simp
    · simp [h]

end Einstein1916.Grundlage
