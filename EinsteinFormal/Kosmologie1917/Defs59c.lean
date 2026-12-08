import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Definitions: *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 1, pp. 142–143, leg 59c

A discrete system of equal-mass point stars for the sentence of pp. 142–143 and footnote 1 of p. 143 ("ρ ist die
mittlere Dichte der Materie, gebildet für einen Raum, der groß ist gegenüber der Distanz benachbarter Fixsterne, aber
klein gegenüber den Abmessungen des ganzen Sternsystems").

Legs 59 and 59b constructed continuous radial densities with finite potential at infinity for which ρ r² does not tend
to 0, leaving the stars themselves, their positions, and the discrete local average unformalized. Here each shell n ≥ 1
consists of all points of the cubic lattice `(starH m n) · ℤ³` inside the spherical shell
`starR n ≤ ‖p‖ ≤ starR n + starW n`, where:
* `starR n = 2^(15n)` is the inner radius of shell n;
* `starW n = 2^(12n) = (starR n)^(4/5)` is its thickness;
* `starH m n = m^(1/3) · 2^(10n)` is its lattice spacing, so `m / (starH m n)^3 = 1 / (starR n)^2`;
* `starA n = 2^(11n) = (starR n)^(11/15)` is the side of the footnote-1 averaging cube (`starA n / starH m n → ∞` and
  `starA n / starR n → 0`);
* `starB n = 2^(14n) = (starR n)^(14/15)` is a wider averaging cube side (`starB n / starR n → 0`) over which the
  discrete mean density times r² tends to 0, demonstrating that footnote 1 does not fix the averaging scale.

None of these definitions is in the paper.
-/

set_option autoImplicit false

namespace Einstein1917.Kosmologie

open scoped BigOperators

/-- A point of three-dimensional Euclidean space ℝ³. -/
abbrev Pt3 := Fin 3 → ℝ

/-- Euclidean norm on ℝ³: √(x₁² + x₂² + x₃²). -/
noncomputable def norm3 (x : Pt3) : ℝ := Real.sqrt (∑ i : Fin 3, (x i) ^ 2)

/-- Euclidean distance on ℝ³. -/
noncomputable def dist3 (x y : Pt3) : ℝ := norm3 (fun i => x i - y i)

/-- Closed axis-aligned cube of side `a` centred at `x`. -/
def cube3 (x : Pt3) (a : ℝ) : Set Pt3 := {p | ∀ i : Fin 3, |p i - x i| ≤ a / 2}

/-- Inner radius of shell `n`: `2^(15n)`. -/
def starR (n : ℕ) : ℝ := (2 : ℝ) ^ (15 * n)

/-- Thickness of shell `n`: `2^(12n) = (starR n)^(4/5)`. -/
def starW (n : ℕ) : ℝ := (2 : ℝ) ^ (12 * n)

/-- Cubic lattice spacing in shell `n` for stars of fixed mass `m`: `m^(1/3) · 2^(10n)`. -/
noncomputable def starH (m : ℝ) (n : ℕ) : ℝ := m ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (10 * n)

/-- Averaging cube side for footnote 1: `2^(11n) = (starR n)^(11/15)`. -/
def starA (n : ℕ) : ℝ := (2 : ℝ) ^ (11 * n)

/-- Wider averaging cube side showing scale sensitivity: `2^(14n) = (starR n)^(14/15)`. -/
def starB (n : ℕ) : ℝ := (2 : ℝ) ^ (14 * n)

/-- Map an integer triple `k : Fin 3 → ℤ` to the cubic lattice `h · ℤ³`. -/
def latPt (h : ℝ) (k : Fin 3 → ℤ) : Pt3 := fun i => (k i : ℝ) * h

/-- Finite integer cube `[-B, B]³ ⊆ ℤ³`. -/
def box3 (B : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(B : ℤ)) (B : ℤ)

/-- Integer lattice coordinates of the stars in shell `n` (empty for `n = 0`). -/
noncomputable def shellIdx (m : ℝ) (n : ℕ) : Finset (Fin 3 → ℤ) :=
  if n = 0 then ∅
  else
    let h := starH m n
    let B := Nat.ceil (2 * starR n / h)
    (box3 B).filter fun k =>
      starR n ≤ norm3 (latPt h k) ∧ norm3 (latPt h k) ≤ starR n + starW n

/-- The finite set of star positions in shell `n`. -/
noncomputable def shellStars (m : ℝ) (n : ℕ) : Finset Pt3 :=
  (shellIdx m n).image (latPt (starH m n))

/-- The total stellar mass of shell `n`: `m` times the number of stars in shell `n`. -/
noncomputable def shellMass (m : ℝ) (n : ℕ) : ℝ := m * ((shellStars m n).card : ℝ)

/-- Exact discrete cumulative stellar mass inside radius `r`: the sum of `m` over all stars of shells with
`starR n ≤ r` whose radius is at most `r`. (Since `starR n = 2^(15n) > r` once `n > ⌈r⌉`, the sum over `n ≤ ⌈r⌉`
captures every star of the infinite system inside radius `r`.) -/
noncomputable def starCumMass (m r : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (Nat.ceil (max r 0) + 1),
    m * (((shellStars m n).filter fun p => norm3 p ≤ r).card : ℝ)

/-- The finite set of stars of shell `n` lying inside the closed cube of side `a` centred at `x`. -/
noncomputable def cubeStars (m : ℝ) (n : ℕ) (x : Pt3) (a : ℝ) : Finset Pt3 :=
  (shellStars m n).filter fun p => ∀ i : Fin 3, |p i - x i| ≤ a / 2

/-- Discrete local mean density of shell `n` over the cube of side `a` centred at `x`:
total stellar mass in the cube divided by its volume `a³`. -/
noncomputable def cubeMean (m : ℝ) (n : ℕ) (x : Pt3) (a : ℝ) : ℝ :=
  m * ((cubeStars m n x a).card : ℝ) / a ^ 3

/-- Magnitude of the Newtonian potential contribution of shell `n` at `x`: `K · ∑_{p ∈ shellStars m n} m / ‖x − p‖`. -/
noncomputable def shellPotTerm (K m : ℝ) (n : ℕ) (x : Pt3) : ℝ :=
  K * ∑ p ∈ shellStars m n, m / dist3 x p

/-- Exact 3D discrete Newtonian potential of the infinite star system at `x`: `−∑_{n} shellPotTerm K m n x`. -/
noncomputable def starPot3D (K m : ℝ) (x : Pt3) : ℝ :=
  -(∑' n : ℕ, shellPotTerm K m n x)

/-- Radial Gauss potential of the discrete cumulative stellar mass distribution: `K ∫₁^r starCumMass m s / s² ds`. -/
noncomputable def starGaussPot (K m r : ℝ) : ℝ :=
  K * ∫ s in (1 : ℝ)..r, starCumMass m s / s ^ 2

end Einstein1917.Kosmologie
