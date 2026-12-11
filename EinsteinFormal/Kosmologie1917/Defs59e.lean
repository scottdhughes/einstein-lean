import EinsteinFormal.Kosmologie1917.Defs59c

/-!
# Definitions: *Kosmologische Betrachtungen* (1917), § 1, pp. 142–143, leg 59e — Continuous Averaging-Scale Regimes

Complements leg 59c (`Defs59c`, `EqStars143`), which exhibited two isolated averaging cube scales
`starA n = (starR n)^(11/15)` and `starB n = (starR n)^(14/15)`. Here we parameterize the averaging cube
side continuously by an exponent `β : ℝ`, `starScale β n = (starR n)^β`:

* `starScale β n`: averaging cube side `(starR n)^β = (2^(15n))^β`.
* `inMiddleShell n x`: middle-half locus `starR n + starW n / 4 ≤ norm3 x ≤ starR n + 3 * starW n / 4`.
* `normedCubeMean m n x a`: normalized discrete local observable `‖x‖² · cubeMean m n x a`.
* `critMidCenter n`, `critOuterCenter n`: two concrete center sequences inside `inMiddleShell n` testing the
  critical shell-thickness threshold `β = 4/5` (`starScale (4/5) n = starW n`).
-/

namespace Einstein1917.Kosmologie

/-- Continuous power-law averaging cube side `a_n = R_n^β = (starR n)^β`. -/
noncomputable def starScale (β : ℝ) (n : ℕ) : ℝ :=
  (starR n) ^ β

/-- Middle half `M_n` of spherical shell `n`: points whose norm lies in `[R_n + W_n / 4, R_n + 3 W_n / 4]`. -/
def inMiddleShell (n : ℕ) (x : Pt3) : Prop :=
  starR n + starW n / 4 ≤ norm3 x ∧ norm3 x ≤ starR n + 3 * starW n / 4

/-- Normalized discrete local mean density `q_n(x) = ‖x‖² · cubeMean m n x a`. -/
noncomputable def normedCubeMean (m : ℝ) (n : ℕ) (x : Pt3) (a : ℝ) : ℝ :=
  norm3 x ^ 2 * cubeMean m n x a

/-- Shell-midpoint test sequence `(R_n + W_n / 2, 0, 0)` inside `inMiddleShell n`. -/
noncomputable def critMidCenter (n : ℕ) : Pt3 :=
  ![starR n + starW n / 2, 0, 0]

/-- Outer-quarter test sequence `(R_n + 3 W_n / 4, 0, 0)` inside `inMiddleShell n`. -/
noncomputable def critOuterCenter (n : ℕ) : Pt3 :=
  ![starR n + 3 * starW n / 4, 0, 0]

end Einstein1917.Kosmologie
