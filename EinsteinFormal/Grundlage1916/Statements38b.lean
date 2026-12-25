import EinsteinFormal.Grundlage1916.Defs38b

/-!
# Statements: 3D Newtonian and retarded potential integrals of a homogeneous sphere, leg 38b

Same layout as `EinsteinFormal.Grundlage1916.Statements38`: each statement is a `Prop`, proved in
`EinsteinFormal.Grundlage1916.Proofs38b`.

For a homogeneous sphere centred at the origin this leg derives from the integrals what `Statements37.lean` ((68a)),
`Statements38.lean` ((70a)), `Naeherung1916/Statements45.lean` ((9)) and `Gravitationswellen1918/Statements39–40.lean` ((7),
(11)) take as a closed form. Not stated: the integrals for any other source, and with them (68a), (9) and (7) in general.
* `EqSphericalWave`: every `C²` outgoing or incoming spherical wave `f(t ± r)/r` satisfies the exact 3+1D
  homogeneous wave equation `Δu − ∂²u/∂t² = 0` wherever `r ≠ 0`.
* `EqBallPotIntegral`: the potential of a homogeneous solid ball from the Lebesgue integral over it: for every `R > 0`, `ρ₀`, `C`,
  and every `x : Pt` (interior, exterior, boundary, and origin), `ρ₀ / |x - y|` is Lebesgue integrable on `ball3 R`,
  `newtonBallPot C ρ₀ R x = ballPot C ρ₀ R x` identically, and `Δ(newtonBallPot (κ / 8π) ρ₀ R)` equals `κ ρ₀ / 2`
  inside the ball and `0` outside.
* `EqRetardedBallPot`: the retarded potential integral `retardedBallPot C R g` of a ball of radius `R > 0` whose density `g(t)` is
  continuous and the same in the whole ball: Lebesgue integrability for every `x`; its value for `0 < r < R` and for `r > R` in
  terms of given successive antiderivatives `(G, H, K)` of `g`; and `(Δ − ∂²/∂t²)(retardedBallPot (1 / 4π) R g) = g(t)` for
  `0 < r < R` and `0` for `r > R`. The values at the centre and on the surface are not stated.
-/

namespace Einstein1916.Grundlage

open MeasureTheory
open Einstein1915.Nov4 (Pt)
open Einstein1915.Nov18 (rr)

/-- Exact 3+1D homogeneous wave equation for outgoing (`s = -1`) and incoming (`s = 1`) spherical waves
`u(x) = f(x₄ + s r) / r`: for every `C²` profile `f : ℝ → ℝ` and every `x : Pt` with `rr x ≠ 0`,
`Δu − ∂²u/∂x₄² = 0`. -/
def EqSphericalWave : Prop :=
  ∀ (f : ℝ → ℝ) (s : ℝ) (x : Pt), (s = 1 ∨ s = -1) → ContDiff ℝ 2 f → rr x ≠ 0 →
    dalembert (fun z => f (z 3 + s * rr z) / rr z) x = 0

/-- pp. 818–820, (68a) and (70a), deriving `ballPot` from the Newtonian potential of a homogeneous solid ball as a
Lebesgue integral: for every `C ρ₀ R : ℝ` with `0 < R` and every `x : Pt`,
(i) `y ↦ ρ₀ / |x - y|` is Lebesgue integrable on `ball3 R`;
(ii) `newtonBallPot C ρ₀ R x = ballPot C ρ₀ R x` identically (inside, outside, boundary, and origin);
(iii) for `C = κ / (8π)`, `Δ(newtonBallPot (κ / (8π)) ρ₀ R) x = κ ρ₀ / 2` for `rr x < R` and `0` for `R < rr x`. -/
def EqBallPotIntegral : Prop :=
  ∀ (C ρ₀ R : ℝ), 0 < R →
    (∀ x : Pt, IntegrableOn (fun y : Fin 3 → ℝ => ρ₀ / dist3Pt x y) (ball3 R) volume)
    ∧ (∀ x : Pt, newtonBallPot C ρ₀ R x = ballPot C ρ₀ R x)
    ∧ (∀ (κ : ℝ) (x : Pt), rr x < R → lap3 (newtonBallPot (κ / (8 * Real.pi)) ρ₀ R) x = κ * ρ₀ / 2)
    ∧ (∀ (κ : ℝ) (x : Pt), R < rr x → lap3 (newtonBallPot (κ / (8 * Real.pi)) ρ₀ R) x = 0)

/-- Exact 3D Kirchhoff retarded potential integral for a spatially uniform time-varying spherical source `g(t)` of
radius `R > 0` (the integral of `Naeherung1916` (9) and `Gravitationswellen1918` (7) for this source):
for every `C R : ℝ` with `0 < R` and every continuous `g : ℝ → ℝ` with successive antiderivatives `G, H, K`
(`G' = g`, `H' = G`, `K' = H`),
(i) `y ↦ g(x₄ - |x - y|) / |x - y|` is Lebesgue integrable on `ball3 R` for every `x : Pt`;
(ii) outside the sphere (`R < rr x`), `retardedBallPot C R g x` equals the outgoing spherical wave
`-C * (2π / r) * (R * (H(t - r + R) + H(t - r - R)) + K(t - r - R) - K(t - r + R))`;
(iii) inside the sphere (`0 < rr x < R`), `retardedBallPot C R g x` equals
`-C * (4π H(t) + (2π / r) * (R * (H(t - R - r) - H(t - R + r)) + K(t - R - r) - K(t - R + r)))`;
(iv) for `C = 1 / (4π)`, `dalembert (retardedBallPot (1 / (4π)) R g) x` equals `0` for `R < rr x` and `g (x 3)` for
`0 < rr x ∧ rr x < R`. -/
def EqRetardedBallPot : Prop :=
  ∀ (C R : ℝ) (g G H K : ℝ → ℝ), 0 < R → Continuous g →
    (∀ t, HasDerivAt G (g t) t) → (∀ t, HasDerivAt H (G t) t) → (∀ t, HasDerivAt K (H t) t) →
    (∀ x : Pt, IntegrableOn (fun y : Fin 3 → ℝ => g (x 3 - dist3Pt x y) / dist3Pt x y) (ball3 R) volume)
    ∧ (∀ x : Pt, R < rr x →
        retardedBallPot C R g x =
          -C * (2 * Real.pi / rr x) *
            (R * (H (x 3 - rr x + R) + H (x 3 - rr x - R))
              + K (x 3 - rr x - R) - K (x 3 - rr x + R)))
    ∧ (∀ x : Pt, 0 < rr x → rr x < R →
        retardedBallPot C R g x =
          -C * (4 * Real.pi * H (x 3) + (2 * Real.pi / rr x) *
            (R * (H (x 3 - R - rr x) - H (x 3 - R + rr x))
              + K (x 3 - R - rr x) - K (x 3 - R + rr x))))
    ∧ (∀ x : Pt, R < rr x → dalembert (retardedBallPot (1 / (4 * Real.pi)) R g) x = 0)
    ∧ (∀ x : Pt, 0 < rr x → rr x < R →
        dalembert (retardedBallPot (1 / (4 * Real.pi)) R g) x = g (x 3))

end Einstein1916.Grundlage
