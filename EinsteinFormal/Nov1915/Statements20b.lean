import EinsteinFormal.Nov1915.Statements20

/-!
# Statements: planarity, uniqueness and global continuation of orbits (18 November 1915), leg 20b

Same layout as `EinsteinFormal.Nov1915.Statements20`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs20b`.

Three points that `Statements9.lean` and `Statements20.lean` leave open:
* `PlanarMotion` (p. 835, "in der Bahnebene"): for a motion x with velocity v (`Moves x v`) and d²x_ν/ds² = f(s) x_ν
  (ν = 1, 2, 3) for all s, of which (7a) and (7b) are cases, L = x × v is constant and perpendicular to x and to v. If
  L ≠ 0, one proper rotation puts x and v in the plane y₃ = 0 with y₁y′₂ − y₂y′₁ = ‖L‖, twice the areal velocity. (For L = 0 no
  plane is singled out, and none is stated.)
* `HalfOrbitUnique` (p. 838): for one cubic of (11) with α > 0, roots 0 ≤ α₁ < α₂ and α(α₁ + α₂) ≤ ¼, two strictly
  increasing solutions that start at the same angle φ₁ with the value α₁ and end with α₂ end at the same angle and agree on
  the interval between. α₁ = 0 is admitted; it is infinite distance, not an aphelion.
* `GlobalOrbitExists` (p. 838): for the parameters of `OrbitExists` there is a `2L`-periodic solution of (11) on all of ℝ,
  strictly monotone between aphelion and perihelion on each half-revolution; for n ∈ ℕ the advance n(2L − 2π) of n
  revolutions obeys n times the `Eq13` bounds. That a given arc of (11) extends to such a solution, or to only one, is not stated.

Not formalized here: that (7b) is the equation of motion of the field to the order considered; `PlanarMotion` assumes
only the form of the acceleration.
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4

/-- p. 835, "in der Bahnebene" (a hypothesis of `Polar` in `Statements9.lean`): for a motion x with velocity v and
d²x_ν/ds² = f(s) x_ν (ν = 1, 2, 3) for all s, L = x × v is constant and L · x = L · v = 0; and if L ≠ 0 there is one R ∈ SO(3)
that puts x and v in the plane y₃ = 0, with y₁ y'₂ − y₂ y'₁ = ‖L‖, twice the areal velocity. -/
def PlanarMotion : Prop :=
  ∀ (x v : ℝ → Pt) (f : ℝ → ℝ), Moves x v →
    (∀ s (ν : Fin 4), ν ≠ 3 → HasDerivAt (fun s => v s ν) (f s * x s ν) s) →
    ∃ L₀ L₁ L₂ : ℝ,
      (∀ s, x s 1 * v s 2 - x s 2 * v s 1 = L₀
          ∧ x s 2 * v s 0 - x s 0 * v s 2 = L₁
          ∧ x s 0 * v s 1 - x s 1 * v s 0 = L₂)
      ∧ (∀ s, L₀ * x s 0 + L₁ * x s 1 + L₂ * x s 2 = 0
            ∧ L₀ * v s 0 + L₁ * v s 1 + L₂ * v s 2 = 0)
      ∧ (L₀ ^ 2 + L₁ ^ 2 + L₂ ^ 2 ≠ 0 →
          ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
            R.transpose * R = 1 ∧ R.det = 1
            ∧ ∀ s, (∑ j : Fin 3, R 2 j * x s j.castSucc) = 0
              ∧ (∑ j : Fin 3, R 2 j * v s j.castSucc) = 0
              ∧ (∑ j : Fin 3, R 0 j * x s j.castSucc) * (∑ j : Fin 3, R 1 j * v s j.castSucc)
                - (∑ j : Fin 3, R 1 j * x s j.castSucc) * (∑ j : Fin 3, R 0 j * v s j.castSucc)
                = Real.sqrt (L₀ ^ 2 + L₁ ^ 2 + L₂ ^ 2))

/-- p. 838, uniqueness of the half-orbit of (11): under the hypotheses of `HalfOrbitExists`, two strictly increasing
solutions of (11) for the same A, B, α that have the value α₁ at the same angle φ₁ and reach α₂ reach it at the same angle φ₂
and agree on [φ₁, φ₂]. α₁ is the aphelion if α₁ > 0; α₁ = 0 is infinite distance. -/
def HalfOrbitUnique : Prop :=
  ∀ (A B α α₁ α₂ φ₁ φ₂ ψ₂ : ℝ) (X X' Y Y' : ℝ → ℝ),
    0 < α → 0 ≤ α₁ → α₁ < α₂ → P11 A B α α₁ = 0 → P11 A B α α₂ = 0 →
    α * (α₁ + α₂) ≤ 1 / 4 →
    φ₁ < φ₂ → φ₁ < ψ₂ →
    (∀ φ ∈ Set.Icc φ₁ φ₂, HasDerivAt X (X' φ) φ) →
    (∀ φ ∈ Set.Icc φ₁ φ₂, X' φ ^ 2 = P11 A B α (X φ)) →
    StrictMonoOn X (Set.Icc φ₁ φ₂) → X φ₁ = α₁ → X φ₂ = α₂ →
    (∀ φ ∈ Set.Icc φ₁ ψ₂, HasDerivAt Y (Y' φ) φ) →
    (∀ φ ∈ Set.Icc φ₁ ψ₂, Y' φ ^ 2 = P11 A B α (Y φ)) →
    StrictMonoOn Y (Set.Icc φ₁ ψ₂) → Y φ₁ = α₁ → Y ψ₂ = α₂ →
    ψ₂ = φ₂ ∧ ∀ φ ∈ Set.Icc φ₁ φ₂, Y φ = X φ

/-- p. 838, a periodic orbit of (11): for the parameters of `OrbitExists` there are L > 0 and a differentiable X on ℝ with
derivative X', of period 2L, that satisfies (11) everywhere. For every integer n it is at aphelion at 2nL and at perihelion
at (2n + 1)L, strictly monotone between. For n ∈ ℕ the advance n(2L − 2π) of n revolutions lies between n · 3πk and
n · (3πk + 32πk²), k = α/(a(1 − e²)). -/
def GlobalOrbitExists : Prop :=
  ∀ (A B α a e : ℝ), 0 < α → 0 < a → 0 < e → e < 1 →
    P11 A B α (1 / (a * (1 + e))) = 0 → P11 A B α (1 / (a * (1 - e))) = 0 →
    α / (a * (1 - e ^ 2)) ≤ 1 / 8 →
    ∃ (L : ℝ) (X X' : ℝ → ℝ), 0 < L
      ∧ (∀ φ : ℝ, HasDerivAt X (X' φ) φ)
      ∧ (∀ φ : ℝ, X' φ ^ 2 = P11 A B α (X φ))
      ∧ (∀ φ : ℝ, X (φ + 2 * L) = X φ)
      ∧ (∀ n : ℤ, X ((2 * (n : ℝ)) * L) = 1 / (a * (1 + e))
          ∧ X ((2 * (n : ℝ) + 1) * L) = 1 / (a * (1 - e)))
      ∧ (∀ n : ℤ, StrictMonoOn X (Set.Icc ((2 * (n : ℝ)) * L) ((2 * (n : ℝ) + 1) * L))
          ∧ StrictAntiOn X (Set.Icc ((2 * (n : ℝ) - 1) * L) ((2 * (n : ℝ)) * L)))
      ∧ (∀ n : ℕ,
          (n : ℝ) * (3 * Real.pi * (α / (a * (1 - e ^ 2)))) ≤ (n : ℝ) * (2 * L - 2 * Real.pi)
          ∧ (n : ℝ) * (2 * L - 2 * Real.pi)
            ≤ (n : ℝ) * (3 * Real.pi * (α / (a * (1 - e ^ 2))) + 32 * Real.pi * (α / (a * (1 - e ^ 2))) ^ 2))

end Einstein1915.Nov18
