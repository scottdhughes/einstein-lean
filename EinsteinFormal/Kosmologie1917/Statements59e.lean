import EinsteinFormal.Kosmologie1917.Defs59e

/-!
# Statements: *Kosmologische Betrachtungen* (1917), § 1, pp. 142–143, leg 59e: the scale of the mean density

Imports only `Defs59e`; the statements are proved in `Proofs59e`. For the system of point stars `shellStars m n` of leg 59c
(`EqStars143`), which has the two averaging cubes of side `R_n^(11/15)` and `R_n^(14/15)`, `R_n = starR n`, the side is here
`R_n^β` with `2/3 < β < 1`. The shells, the cubes and the exponents are not the paper's.

* `EqStarsScaleRegimes`, for every star mass `m > 0`, uniformly in the centre `x` in the middle half of shell `n`:
  (1) for `2/3 < β < 1` the side divided by the lattice spacing `starH m n` tends to `+∞`, the side divided by `R_n` tends to
      `0`, and for large `n` no star of another shell lies in the cube;
  (2) for `2/3 < β < 4/5`, `‖x‖²` times the mean density has explicit bounds on both sides and tends to `1`;
  (3) for `4/5 < β < 1` it is at most `112 * (starR n) ^ (4/5 - β)` for large `n`, and tends to `0`.
* `EqStarsCriticalScaleBoundary`: for `β = 4/5` the side equals the thickness of the shell. Along the centres `critMidCenter n`
  the product tends to `1`, along `critOuterCenter n` to `3/4`, so it has no limit that is the same for all centres.

Readings: "klein gegenüber den Abmessungen des ganzen Sternsystems" (footnote 1 of p. 143) is read as (1) has it, small against
the inner radius `R_n` of the shell. If it is read as small against the thickness of the shell, only `β < 4/5` is left.

Not stated here: centres outside the middle half of a shell; for `β = 4/5` a limit of the mean density for other centres than
the two sequences (that the cubes meet no other shell is (1), for all centres in the middle half); other averaging regions
than these cubes; and the potential φ, which does not occur. `EqStars143` of leg 59c has, for this system, that the potential of the
stars tends to `0` at infinity along points at distance at least `2^n` from every star of shell `n`, and that the radial potential
of the cumulative mass has a finite limit; near a star the potential of the stars is unbounded.
-/

set_option autoImplicit false

namespace Einstein1917.Kosmologie

open Filter Topology

/-- Beside footnote 1 of p. 143 (unprinted), for every star mass `m > 0`: `normedCubeMean m n x (starScale β n)`, `‖x‖²` times the mean
density of the stars of shell `n` in a cube of side `R_n^β` about `x`, for `x` in the middle half of shell `n`. For `2/3 < β < 1` the
side is large against the lattice spacing of the stars and small against `R_n`, and for large `n` the cube has no star of another
shell. The product tends to `1` for `2/3 < β < 4/5`, and to `0` for `4/5 < β < 1`, where it is at most `112 R_n^{4/5 − β}` for large `n`;
both limits are uniform in `x`. -/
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

/-- Beside footnote 1 of p. 143 (unprinted), for every star mass `m > 0`: for `β = 4/5` the side of the cube equals the thickness of the
shell, and `normedCubeMean` tends to `1` for the centres `critMidCenter n` and to `3 / 4` for the centres `critOuterCenter n`, both in
the middle half of the shell. -/
def EqStarsCriticalScaleBoundary : Prop :=
  ∀ m : ℝ, 0 < m →
    (∀ n : ℕ, starScale ((4 : ℝ) / 5) n = starW n ∧
      inMiddleShell n (critMidCenter n) ∧ inMiddleShell n (critOuterCenter n)) ∧
    Tendsto (fun n => normedCubeMean m n (critMidCenter n) (starScale ((4 : ℝ) / 5) n)) atTop (𝓝 1) ∧
    Tendsto (fun n => normedCubeMean m n (critOuterCenter n) (starScale ((4 : ℝ) / 5) n)) atTop (𝓝 (3 / 4 : ℝ))

end Einstein1917.Kosmologie
