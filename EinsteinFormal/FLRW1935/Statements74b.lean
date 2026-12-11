import EinsteinFormal.FLRW1935.Defs74b

/-!
# Statements for FLRW (1935–1937) Physical Lorentzian Domain, leg 74b

Strictly proof-isolated statement file (imports only `Defs74b`). Makes explicit the physical signature boundary of
`gRW k a` in reduced-circumference coordinates:

* `EqFLRWLorentzianDomain`:
  (1) `rwLorentzianChart k a x → rwChart k x`;
  (2) signature characterization: whenever `a(t) ≠ 0`, `r ≠ 0`, `sin θ ≠ 0`, `gRW k a x` has mostly-minus
      Lorentzian signature `(−, −, −, +)` IF AND ONLY IF `0 < 1 − k r²` (yielding `(gRW k a x).det < 0`);
  (3) explicit split-signature `(+, −, −, +)` witness on `k = 1, r = 2, θ = π/2, a = 1` beyond the `r = 1`
      algebraic chart boundary (outside the closed `S³` `sin χ` image), where `rwChart 1 x₀` holds algebraically with metric `diag(1/3, −4, −4, 1)` and positive determinant `> 0`.
-/

namespace Einstein1935.FLRW

open Matrix
open EinsteinFormal.Core

/-- Unprinted: exact Lorentzian-signature characterization and exterior split-signature witness beyond the
`1 − k r² = 0` algebraic chart boundary for `gRW k a`. -/
def EqFLRWLorentzianDomain : Prop :=
  (∀ k : ℝ, ∀ a : ℝ → ℝ, ∀ x : Point 4, rwLorentzianChart k a x → rwChart k x) ∧
  (∀ k : ℝ, ∀ a : ℝ → ℝ, ∀ x : Point 4,
    a (x 3) ≠ 0 → x 0 ≠ 0 → Real.sin (x 1) ≠ 0 →
    (isLorentzianDiag (gRW k a x) ↔ 0 < 1 - k * x 0 ^ 2) ∧
    (0 < 1 - k * x 0 ^ 2 → (gRW k a x).det < 0)) ∧
  (let x₀ : Point 4 := ![2, Real.pi / 2, 0, 0]
   rwChart 1 x₀ ∧
   gRW 1 (fun _ => 1) x₀ = Matrix.diagonal ![(1 : ℝ) / 3, -4, -4, 1] ∧
   0 < gRW 1 (fun _ => 1) x₀ 0 0 ∧
   0 < (gRW 1 (fun _ => 1) x₀).det ∧
   ¬ isLorentzianDiag (gRW 1 (fun _ => 1) x₀))

end Einstein1935.FLRW
