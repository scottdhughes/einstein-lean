import EinsteinFormal.Kosmologie1917.Defs59e

/-!
# Statements: *Kosmologische Betrachtungen* (1917), § 1, pp. 142–143, leg 59e — Continuous Averaging-Scale Regimes

Strictly proof-isolated statement file (imports only `Defs59e`). Upgrades leg 59c (`EqStars143`) from the two
isolated exponents `11/15` and `14/15` to the complete classification over all intermediate scale exponents
`β ∈ (2/3, 1)` on the discrete point-star system `shellStars m n`:

* `EqStarsScaleRegimes`: for every star mass `m > 0`:
  (1) Admissibility (`2/3 < β < 1`): for EVERY `β ∈ (2/3, 1)`, `starScale β n / starH m n → +∞`,
      `starScale β n / starR n → 0`, and eventually no star from any other shell `k ≠ n` enters `cube3 x (starScale β n)`
      uniformly over `x ∈ inMiddleShell n`.
  (2) Sub-thickness uniform limit (`2/3 < β < 4/5`): for EVERY `β ∈ (2/3, 4/5)`, `normedCubeMean m n x (starScale β n)`
      satisfies explicit two-sided bounds and converges UNIFORMLY over `x ∈ inMiddleShell n` to `1`.
  (3) Super-thickness quantitative decay (`4/5 < β < 1`): for EVERY `β ∈ (4/5, 1)`, eventually
      `0 ≤ normedCubeMean m n x (starScale β n) ≤ 112 * (starR n) ^ (4/5 - β)` and `normedCubeMean → 0`
      UNIFORMLY over all `x ∈ inMiddleShell n`.
* `EqStarsCriticalScaleBoundary`: at the shell-thickness transition exponent `β = 4/5` (`starScale (4/5) n = starW n`),
  both `critMidCenter n` and `critOuterCenter n` lie inside `inMiddleShell n`, yet `normedCubeMean` converges to `1`
  along `critMidCenter` and to `3 / 4` along `critOuterCenter`, proving loss of center-independence at `β = 4/5`.
-/

set_option autoImplicit false

namespace Einstein1917.Kosmologie

open Filter Topology

/-- Complete two-regime uniform phase transition of the normalized discrete mean density
`normedCubeMean m n x (starScale β n)` over all admissible intermediate scale exponents `2/3 < β < 1`
(sub-thickness uniform convergence to `1` for `2/3 < β < 4/5` vs. explicit `112 R_n^{4/5 − β}` uniform decay to `0`
for `4/5 < β < 1`). -/
def EqStarsScaleRegimes : Prop :=
  ∀ m : ℝ, 0 < m →
    (∀ β : ℝ, 2 / 3 < β → β < 1 →
      Tendsto (fun n => starScale β n / starH m n) atTop atTop ∧
      Tendsto (fun n => starScale β n / starR n) atTop (𝓝 0) ∧
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x : Pt3, inMiddleShell n x →
        ∀ k : ℕ, k ≠ n → ∀ p ∈ shellStars m k, p ∉ cube3 x (starScale β n))) ∧
    (∀ β : ℝ, 2 / 3 < β → β < 4 / 5 →
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x : Pt3, inMiddleShell n x →
        (1 - starH m n / starScale β n) ^ 3 ≤ normedCubeMean m n x (starScale β n) ∧
        normedCubeMean m n x (starScale β n) ≤
          (1 + 3 * starW n / (4 * starR n)) ^ 2 * (1 + starH m n / starScale β n) ^ 3) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x : Pt3, inMiddleShell n x →
        |normedCubeMean m n x (starScale β n) - 1| < ε)) ∧
    (∀ β : ℝ, 4 / 5 < β → β < 1 →
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x : Pt3, inMiddleShell n x →
        0 ≤ normedCubeMean m n x (starScale β n) ∧
        normedCubeMean m n x (starScale β n) ≤ 112 * (starR n) ^ ((4 : ℝ) / 5 - β)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x : Pt3, inMiddleShell n x →
        |normedCubeMean m n x (starScale β n)| < ε))

/-- At the critical shell-thickness exponent `β = 4/5` (`a_n = W_n = R_n^{4/5}`), `normedCubeMean` converges to `1`
for centered middle-shell cubes (`critMidCenter n`) and to `3 / 4` for shifted outer-quarter cubes
(`critOuterCenter n`), proving center-dependent splitting precisely at `β = 4/5`. -/
def EqStarsCriticalScaleBoundary : Prop :=
  ∀ m : ℝ, 0 < m →
    (∀ n : ℕ, starScale ((4 : ℝ) / 5) n = starW n ∧
      inMiddleShell n (critMidCenter n) ∧ inMiddleShell n (critOuterCenter n)) ∧
    Tendsto (fun n => normedCubeMean m n (critMidCenter n) (starScale ((4 : ℝ) / 5) n)) atTop (𝓝 1) ∧
    Tendsto (fun n => normedCubeMean m n (critOuterCenter n) (starScale ((4 : ℝ) / 5) n)) atTop (𝓝 (3 / 4 : ℝ))

end Einstein1917.Kosmologie
