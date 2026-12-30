import EinsteinFormal.Core.PolyImage
import EinsteinFormal.Nov1915.Defs80i

/-!
# Definitions for leg 80j

A family of metrics g_μν = e^{2u} diag(−1, −1, −1, 1), u a polynomial with terms of the degrees 4, …, 23 only (`confU`, `confG`), its 17515
coefficients the parameters; and the plane wave ds² = dx₄² − dx₁² − dx₂² − dx₃² + (x₁² − x₂²)(dx₃ − dx₄)² (`waveG`). The set of the exponents,
`expo`, is defined in `EinsteinFormal.Core.PolyImage`: the k = (k₁, …, k₄) with 4 ≤ k₁ + … + k₄ ≤ 23.
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 EinsteinCore.Wave

/-- u_c(x) = Σ_k c_k x₁^{k₁} x₂^{k₂} x₃^{k₃} x₄^{k₄}, over the exponents k with 4 ≤ k₁ + … + k₄ ≤ 23 (`expo`). -/
noncomputable def confU (c : expo → ℝ) (x : Pt) : ℝ := ∑ k, c k * ∏ i, x i ^ k.1 i

/-- g_μν = e^{2u_c} diag(−1, −1, −1, 1). -/
noncomputable def confG (c : expo → ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Real.exp (2 * confU c x) • Matrix.diagonal ![-1, -1, -1, 1]

/-- The g_μν of ds² = dx₄² − dx₁² − dx₂² − dx₃² + (x₁² − x₂²)(dx₃ − dx₄)². -/
noncomputable def waveG (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => Matrix.diagonal ![-1, -1, -1, 1] μ ν + (x 0 ^ 2 - x 1 ^ 2) * (![0, 0, 1, -1] μ * ![0, 0, 1, -1] ν)

end Einstein1915.Nov25
