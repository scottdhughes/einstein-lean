import EinsteinFormal.Brownsche1905.Defs65

/-!
# Statements: diffusion from one point (1905), leg 65g

A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten
suspendierten Teilchen*, Annalen der Physik **17** (1905), 549–560. The statement is a `Prop`, proved in `Proofs65g`:

* `EqPointSource1905`: § 4 (p. 558), "Das Problem, welches mit dem Problem der Diffusion von einem Punkte aus (unter Vernachlässigung der
  Wechselwirkung der diffundierenden Teilchen) übereinstimmt, ist nun mathematisch vollkommen bestimmt; seine Lösung ist:"
  `f(x, t) = (n/√(4πD)) e^{−x²/(4Dt)}/√t`.

`f(x, t) dx` is the number of particles whose X-coordinate has grown by an amount between `x` and `x + dx` from the time `0` to the time `t`; `n` is the
number of all particles. The print has (1), `∂f/∂t = D ∂²f/∂x²`, and "für `x ≷ 0` und `t = 0`" the conditions `f(x, t) = 0` and `∫ f(x, t) dx = n`.
They are read here as follows: `f(x, t)` tends to `0` for `t → 0` at each `x ≠ 0`, and `∫ f(x, t) dx = n` for every `t > 0`. That `f ≥ 0` is
used too: `f(x, t) dx` is a number of particles. With the conditions read in this way it cannot be left out: this is the last part of the statement.
-/

namespace Einstein1905.Brownsche

open MeasureTheory Filter Topology

/-- § 4 (p. 558): the conditions for `f(x, t)`. For `t > 0`, `f` has the derivatives in (1), `∂f/∂t = D ∂²f/∂x²` holds, `∂f/∂t` is continuous, and
`∫ f(x, t) dx = n`; and `f(x, t) → 0` for `t → 0` at each `x ≠ 0`. That the derivatives exist and that `∂f/∂t` is continuous is not in the print. -/
def PointSource (n D : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, 0 < t → DifferentiableAt ℝ (f x) t ∧ DifferentiableAt ℝ (fun y => f y t) x ∧ DifferentiableAt ℝ (deriv fun y => f y t) x ∧
    deriv (f x) t = D * deriv (deriv fun y => f y t) x) ∧
  ContinuousOn (fun p : ℝ × ℝ => deriv (f p.1) p.2) {p | 0 < p.2} ∧
  (∀ t, 0 < t → Integrable (fun x => f x t) ∧ ∫ x, f x t = n) ∧
  ∀ x, x ≠ 0 → Tendsto (f x) (𝓝[>] 0) (𝓝 0)

/-- § 4 (p. 558): for `n > 0` and `D > 0`,

1. `f(x, t) = (n/√(4πDt)) e^{−x²/(4Dt)}` meets the conditions, and is not negative;
2. it is the only `f ≥ 0` that meets them: the problem is "mathematisch vollkommen bestimmt";
3. unprinted: with the conditions read as in `PointSource`, and without `f ≥ 0`, it is not the only one. The proof takes `(1 + x/t)` times the `f` of 1. -/
def EqPointSource1905 : Prop :=
  ∀ n D : ℝ, 0 < n → 0 < D →
    (PointSource n D (brownianDensity n D) ∧ ∀ x t, 0 < t → 0 ≤ brownianDensity n D x t) ∧
    (∀ f : ℝ → ℝ → ℝ, PointSource n D f → (∀ x t, 0 < t → 0 ≤ f x t) → ∀ x t, 0 < t → f x t = brownianDensity n D x t) ∧
    ∃ f : ℝ → ℝ → ℝ, PointSource n D f ∧ ∃ x t, 0 < t ∧ f x t ≠ brownianDensity n D x t

end Einstein1905.Brownsche
