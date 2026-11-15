import EinsteinFormal.Grundlage1916.Defs24

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 9

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 9 "Gleichung der geodätischen Linie (bzw. der Punktbewegung)", pp.
790–792, the displays as printed.

The layer is that of legs 21–24 and of the 4 November 1915 paper. A point of the continuum is `Pt` (four real
coordinates, Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a field of fundamental tensors is
`g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; ∂/∂x_σ is `Einstein1915.Nov4.pd`; the bracket [μν, σ] of (21) is
`Einstein1915.Nov4.br g μ ν σ`, whose definition is (21) term for term. A curve is `x : ℝ → Pt`, λ ↦ x(λ), with
dx_ν/dλ = `deriv x λ ν`.

* `wsq g x λ` is w² = g_{μν} dx_μ/dλ dx_ν/dλ of (20a), leg 21's quadratic form `quad` at x(λ).
* `dsdl g x λ` is w = √w² = ds/dλ (Lean's real square root, 0 where w² ≤ 0).
* `len g x λ₁ λ₂` is ∫ds = ∫_{λ₁}^{λ₂} w dλ, the integral of (20) from P₁ = x(λ₁) to P₂ = x(λ₂).
* `kappa g x σ λ` is κ_σ of (20b), with g_{μσ} in its first term; its docstring says why.
* `Stationary g x λ₁ λ₂` is (20), δ{∫ds} = 0.
* `chr23 g μ ν τ y` is the Christoffel symbol {μν, τ} = g^{τα} [μν, α] of (23), with g^{τα} the `gup` of leg 24.
* `flatMetric`, `nullLine` and `nullFamily` are the data of the control `EqNullNotStationary`: the constant field with
  the values (4) of p. 778, a line on which ds = 0, and a family of curves through its two endpoints.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd br)

/-- w² of (20a), p. 791, "w² = g_{μν} dx_μ/dλ dx_ν/dλ", at the parameter value λ of the curve x. -/
noncomputable def wsq (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt) (l : ℝ) : ℝ := quad (g (x l)) (deriv x l)

/-- w of (20a), p. 791, the root of w² (w = ds/dλ). Lean's `Real.sqrt` is 0 where w² ≤ 0. -/
noncomputable def dsdl (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt) (l : ℝ) : ℝ := Real.sqrt (wsq g x l)

/-- ∫ds of (20), p. 790, along the curve x from P₁ = x(λ₁) to P₂ = x(λ₂): ∫_{λ₁}^{λ₂} w dλ, Lean's interval integral
(0 when w is not integrable). -/
noncomputable def len (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt) (l1 l2 : ℝ) : ℝ :=
  ∫ l in l1..l2, dsdl g x l

/-- κ_σ of (20b), p. 791: d/dλ{g_{μσ}/w · dx_μ/dλ} − 1/(2w) · ∂g_{μν}/∂x_σ · dx_μ/dλ · dx_ν/dλ, summed over μ and ν.
The print's first term has g_{μν}, whose free index ν does not match the σ of κ_σ; the partial integration of the δw
term of p. 791 gives g_{μσ}, which is used here. The print's dx_μ/∂λ in the bracket is read as dx_μ/dλ. Where w = 0,
Lean's division gives 0. -/
noncomputable def kappa (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt) (σ : Fin 4) (l : ℝ) : ℝ :=
  deriv (fun l' => (∑ μ, g (x l') μ σ * deriv x l' μ) / dsdl g x l') l
    - 1 / (2 * dsdl g x l) * ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ * deriv x l ν

/-- (20), p. 790, δ{∫_{P₁}^{P₂} ds} = 0, with δ as on pp. 790–791: "Das Zeichen δ entspreche dem Übergang von einem
Punkte der gesuchten geodätischen Linie zu demjenigen Punkte einer benachbarten Kurve, welcher zu dem nämlichen λ
gehört". The curve x is C² on ℝ. For every family of curves X ε that is jointly C² on all of ℝ × ℝ
((ε, λ) ↦ X ε λ), has X 0 = x and keeps the endpoints (X ε λ₁ = x λ₁ and X ε λ₂ = x λ₂ for every ε), the map
ε ↦ ∫ds along X ε has derivative 0 at ε = 0. The C² of x is part of the definition, so that a curve with no admissible
family is not stationary vacuously. (20) is read as stationarity; the "Extremum" of p. 790 is not formalized. -/
def Stationary (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt) (l1 l2 : ℝ) : Prop :=
  ContDiff ℝ 2 x ∧ ∀ X : ℝ → ℝ → Pt, ContDiff ℝ 2 (fun p : ℝ × ℝ => X p.1 p.2) → X 0 = x →
    (∀ ε, X ε l1 = x l1) → (∀ ε, X ε l2 = x l2) → HasDerivAt (fun ε => len g (X ε) l1 l2) 0 0

/-- (23), p. 792, "{μν, τ} = g^{τα} [μν, α]", at the point y: g^{τα} is the contravariant fundamental tensor `gup` of
p. 787 (leg 24), [μν, α] the bracket (21) of p. 791 (`Einstein1915.Nov4.br`). -/
noncomputable def chr23 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) (y : Pt) : ℝ :=
  ∑ α, gup (g y) τ α * br g μ ν α y

/-- The constant field g_{μν} = diag(−1, −1, −1, +1), the values (4) of p. 778, at every point. -/
noncomputable def flatMetric : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun _ => Matrix.diagonal ![-1, -1, -1, 1]

/-- The line λ ↦ λ(e₁ + e₄) (x₁ = x₄ = λ, x₂ = x₃ = 0). In `flatMetric` its ds is 0. -/
def nullLine : ℝ → Pt := fun l => l • ![1, 0, 0, 1]

/-- The family ε, λ ↦ x(λ) + ε λ(1 − λ) e₄ around `nullLine`. For every ε it passes through the line's points at
λ = 0 and λ = 1. -/
def nullFamily (ε : ℝ) : ℝ → Pt := fun l => nullLine l + (ε * (l * (1 - l))) • ![0, 0, 0, 1]

end Einstein1916.Grundlage
