import EinsteinFormal.Nov1915.Statements20

/-!
# Statements: planarity, uniqueness and global continuation of orbits (18 November 1915), leg 20b

Same layout as `EinsteinFormal.Nov1915.Statements20`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs20b`.

This leg closes three mathematical gaps noted in `Statements9.lean` and `Statements20.lean`:
* `PlanarMotion` (p. 835, "in der Bahnebene"): any spatial central-force motion d²x_ν/ds² = f(s) x_ν (ν = 1, 2, 3)—which
  covers both the Newtonian equation (7a) and the post-Newtonian equation (7b)—conserves the 3D angular momentum vector
  L = x × v, stays in the fixed plane orthogonal to L, and when L ≠ 0 admits an explicit proper spatial rotation
  R ∈ SO(3) placing the motion in the coordinate plane y₃ = 0 with constant positive areal velocity ‖L‖.
* `HalfOrbitUnique` (p. 838): any two strictly increasing solutions of (11) running from aphelion α₁ to perihelion α₂
  from the same starting angle φ₁ share the same angle span φ₂ − φ₁ and coincide pointwise on [φ₁, φ₂].
* `GlobalOrbitExists` (p. 838): under the hypotheses of `OrbitExists` and `Eq13`, the perihelion–aphelion orbit
  continues to a globally differentiable `2L`-periodic solution of (11) on all of ℝ, alternating strictly between
  aphelion and perihelion across every revolution n ∈ ℤ with cumulative advance n(2L − 2π) obeying the `Eq13` bounds.

Not formalized here: that (7b) is the equation of motion of the field to the order considered (it is a hypothesis).
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4

/-- p. 835, "in der Bahnebene" (closing the planarity hypothesis of `Polar` in `Statements9.lean`): under any central
acceleration d²x_ν/ds² = f(s) x_ν (ν = 1, 2, 3), the 3D angular momentum vector L = x × v is constant, both x(s) and
v(s) lie in the fixed plane L · x = 0, and whenever L ≠ 0 there exists a proper orthogonal rotation R ∈ SO(3) mapping
the motion into the coordinate plane y₃ = 0 with constant planar areal velocity y₁ y'₂ − y₂ y'₁ = ‖L‖. -/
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

/-- p. 838, uniqueness of the half-orbit of (11) (closing the uniqueness gap noted in `Statements20.lean`): under the
hypotheses of `HalfOrbitExists`, any two strictly increasing solutions of (11) starting at aphelion α₁ at φ₁ and
reaching perihelion α₂ have the same upper endpoint φ₂ and agree identically on [φ₁, φ₂]. -/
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

/-- p. 838, global multi-revolution continuation of the orbit of (11) (closing the continuation gap noted in
`Statements20.lean`): under the hypotheses of `OrbitExists` and `Eq13`, there exist a half-period L > 0 and a globally
differentiable `2L`-periodic solution `(X, X')` of (11) on all of ℝ visiting aphelion at every `2nL` and perihelion at
every `(2n + 1)L`, strictly monotone on each half-revolution, with cumulative perihelion advance `n(2L − 2π)` bounded by
`n · 3πk` and `n · (3πk + 32πk²)` for every number of revolutions `n : ℕ`. -/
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
