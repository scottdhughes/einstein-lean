import EinsteinFormal.Gravitationswellen1918.Defs41

/-!
# Definitions for *Über Gravitationswellen* (1918), § 4

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167; § 4 "Die Emission von
Gravitationswellen durch mechanische Systeme", pp. 161–164, the displays as printed; (7) of p. 156.

The layer is that of leg 41 (`Defs41`): a point of space-time is `Pt`, its fourth coordinate the real time t,
Einstein's x₄ = it, a field is complex-valued, ∂/∂x_c is `pdx` ((1/i) ∂/∂t for c = 4), `aProper a b` is the array with
α₂₂ = a, α₃₃ = −a, α₂₃ = α₃₂ = b, `t9x` is t_μσ of (9). Space is `Sp`, ℝ³ with its Euclidean norm and its volume
(Lebesgue measure); dV₀ is that volume.

* `pt3 x t` is the point (x, t); `sp3 y` the spatial part of a point; `orthE Q x` is Qx for a real 3 × 3 array Q.
* `isoSys T a`: the T_μν are C³, symmetric, and vanish outside |x| ≤ a at every time; `divT T μ y` is the left side of
  the momentum (μ = 1, 2, 3) and energy (μ = 4) equations, Σ_ν ∂T_μν/∂x_ν with x₄ = it.
* `dx4 f` is d/dx₄ = (1/i) d/dt of a function of the time alone; `vint F t` is ∫ F dV₀ at the time t.
* `Jm ρ i j t` is 𝔍_ij of (23); `J3 ρ t` the array of the 𝔍⃛_ij.
* `ret7` is (7), `far7a` is (7a).
* `waveTT a b` is the wave along x₁, a function of t − x₁, with (γ′₂₂ − γ′₃₃)/2 = a, γ′₂₃ = b (and γ′₂₂ + γ′₃₃ = 0).
* `prof κ R ρ i j` is −ϰ/4πR · 𝔍̈_ij as a function of the time; `wave27` the wave of (25), (26) in t − x₁; `turn Q ρ`
  the system turned by Q.
* `brk27 K` is the bracket of (27), `S28 A α` the scalar (28), `inv28 A α` its five quadratic invariants, `ttA A α`
  the array PAP − ½ tr(PAP) P with P = 1 − ααᵀ, `brk30 K` the bracket of (30), `dmean f` the mean over all directions.
* For the earlier paper (Sitzungsberichte 1916, 688–696): `t9errx` is leg 40's `t9err` with x₄ = it; `wave3` a wave
  along x₁, a function of t − x₁, with three components γ′₂₂, γ′₂₃, γ′₃₃; `ext20 A α` the rotation-invariant scalar that
  is, for symmetric A, A₂₂² + 2A₂₃² + A₃₃² at α = (1, 0, 0).

Indices: Einstein's 1, 2, 3, 4 are Lean's 0, 1, 2, 3; on `Sp` and for 3 × 3 arrays his 1, 2, 3 are Lean's 0, 1, 2.
-/

namespace Einstein1918.Gravitationswellen

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)

/-- Space: ℝ³ with its Euclidean norm and its volume. -/
abbrev Sp : Type := EuclideanSpace ℝ (Fin 3)

/-- The point (x, t) of space-time: spatial coordinates x₁, x₂, x₃ and the real time t. -/
noncomputable def pt3 (x : Sp) (t : ℝ) : Pt := ![x 0, x 1, x 2, t]

/-- The spatial part (y₁, y₂, y₃) of a point y of space-time. -/
noncomputable def sp3 (y : Pt) : Sp := WithLp.toLp 2 ![y 0, y 1, y 2]

/-- x ↦ Qx on space, for a real 3 × 3 array Q. -/
noncomputable def orthE (Q : Matrix (Fin 3) (Fin 3) ℝ) (x : Sp) : Sp := WithLp.toLp 2 (Q *ᵥ ⇑x)

/-- An isolated mechanical system of extent a: every T_μν is C³ on space-time, T_μν = T_νμ, and every T_μν vanishes at
every time outside the ball |x| ≤ a. -/
def isoSys (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ) : Prop :=
  (∀ μ ν : Fin 4, ContDiff ℝ 3 (T μ ν)) ∧ (∀ μ ν : Fin 4, T μ ν = T ν μ)
    ∧ ∀ (μ ν : Fin 4) (x : Sp) (t : ℝ), a < ‖x‖ → T μ ν (pt3 x t) = 0

/-- The left side of the momentum equations (μ = 1, 2, 3) and of the energy equation (μ = 4) of p. 162,
Σ_ν ∂T_μν/∂x_ν with x₄ = it, at y. -/
noncomputable def divT (T : Fin 4 → Fin 4 → Pt → ℂ) (μ : Fin 4) (y : Pt) : ℂ := ∑ ν, pdx (T μ ν) ν y

/-- d/dx₄ = (1/i) d/dt of a function of the time alone, at t. -/
noncomputable def dx4 (f : ℝ → ℂ) (t : ℝ) : ℂ := -Complex.I * deriv f t

/-- ∫ F dV₀ at the time t: the integral over space of F(x₀, y₀, z₀, t). -/
noncomputable def vint (F : Pt → ℂ) (t : ℝ) : ℂ := ∫ x : Sp, F (pt3 x t)

/-- (23), p. 163, 𝔍_ij = ∫ x_i x_j ρ dV₀ at the time t. -/
noncomputable def Jm (ρ : Pt → ℝ) (i j : Fin 3) (t : ℝ) : ℝ := ∫ x : Sp, x i * x j * ρ (pt3 x t)

/-- The array of the third time derivatives 𝔍⃛_ij at t. -/
noncomputable def J3 (ρ : Pt → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => deriv (deriv (deriv (Jm ρ i j))) t

/-- (7), p. 156, γ′_μν = −ϰ/2π ∫ T_μν(x₀, y₀, z₀, t − r)/r dV₀, r the distance from x₀ to the point x, at x and the
time t. -/
noncomputable def ret7 (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℂ) (μ ν : Fin 4) (x : Sp) (t : ℝ) : ℂ :=
  -((κ / (2 * Real.pi) : ℝ) : ℂ) * ∫ x₀ : Sp, T μ ν (pt3 x₀ (t - ‖x - x₀‖)) / ((‖x - x₀‖ : ℝ) : ℂ)

/-- (7a), p. 162, γ′_μν = −ϰ/(2πR) ∫ T_μν(x₀, y₀, z₀, t − R) dV₀, at the time t. -/
noncomputable def far7a (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℂ) (R : ℝ) (μ ν : Fin 4) (t : ℝ) : ℂ :=
  -((κ / (2 * Real.pi * R) : ℝ) : ℂ) * vint (T μ ν) (t - R)

/-- The wave along the x₁-axis, a function of t − x₁, with (γ′₂₂ − γ′₃₃)/2 = γ′₂₂ = a, γ′₃₃ = −a, γ′₂₃ = γ′₃₂ = b and
all other components 0. -/
noncomputable def waveTT (a b : ℝ → ℂ) : Pt → Matrix (Fin 4) (Fin 4) ℂ :=
  fun z => aProper (a (z 3 - z 0)) (b (z 3 - z 0))

/-- −ϰ/4πR · 𝔍̈_ij as a function of the time, the right side of (25) and of the earlier paper's γ′_ij; (26) is half the
difference of two of them. -/
noncomputable def prof (κ R : ℝ) (ρ : Pt → ℝ) (i j : Fin 3) : ℝ → ℂ :=
  fun s => ((-(κ / (4 * Real.pi * R)) * deriv (deriv (Jm ρ i j)) s : ℝ) : ℂ)

/-- The wave of (25), (26) along the x₁-axis as a function of t − x₁: (γ′₂₂ − γ′₃₃)/2 and γ′₂₃ the profiles of (26)
and (25). -/
noncomputable def wave27 (κ R : ℝ) (ρ : Pt → ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℂ :=
  waveTT (fun s => (prof κ R ρ 1 1 s - prof κ R ρ 2 2 s) / 2) (prof κ R ρ 1 2)

/-- The system ρ turned by Q: its density at (x, t) is ρ at (Qᵀx, t). -/
noncomputable def turn (Q : Matrix (Fin 3) (Fin 3) ℝ) (ρ : Pt → ℝ) : Pt → ℝ :=
  fun y => ρ (pt3 (orthE Qᵀ (sp3 y)) (y 3))

/-- The bracket of (27) for a real 3 × 3 array K: ((K₂₂ − K₃₃)/2)² + K₂₃². -/
noncomputable def brk27 (K : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ((K 1 1 - K 2 2) / 2) ^ 2 + K 1 2 ^ 2

/-- (28), p. 164, S = −¼ (Σ_μ A_μμ)² + ½ Σ_μ A_μμ Σ_ϱσ A_ϱσ α_ϱ α_σ + ¼ (Σ_ϱσ A_ϱσ α_ϱ α_σ)² + ½ Σ_μν A²_μν
− Σ_μστ A_μσ A_μτ α_σ α_τ. -/
noncomputable def S28 (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) : ℝ :=
  -(1 / 4) * (∑ μ, A μ μ) ^ 2 + 1 / 2 * (∑ μ, A μ μ) * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ)
    + 1 / 4 * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) ^ 2 + 1 / 2 * ∑ μ, ∑ ν, A μ ν ^ 2
    - ∑ μ, ∑ σ, ∑ τ, A μ σ * A μ τ * α σ * α τ

/-- The five scalars homogeneous of the second degree in A built from the four scalars of p. 164, Σ_μ A_μμ,
Σ_μν A²_μν, Σ_μν A_μν α_μ α_ν, Σ_μστ A_μσ A_μτ α_σ α_τ: (Σ A_μμ)², Σ A_μμ · Σ Aαα, (Σ Aαα)², Σ A², Σ AAαα. -/
noncomputable def inv28 (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![(∑ μ, A μ μ) ^ 2, (∑ μ, A μ μ) * (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ), (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) ^ 2,
    ∑ μ, ∑ ν, A μ ν ^ 2, ∑ μ, ∑ σ, ∑ τ, A μ σ * A μ τ * α σ * α τ]

/-- PAP − ½ tr(PAP) P with P = 1 − ααᵀ: for unit α the part of A transverse to α and without trace. -/
noncomputable def ttA (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - Matrix.vecMulVec α α) * A * (1 - Matrix.vecMulVec α α)
    - (1 / 2 * ((1 - Matrix.vecMulVec α α) * A * (1 - Matrix.vecMulVec α α)).trace) • (1 - Matrix.vecMulVec α α)

/-- The bracket of (30), Σ_μν K²_μν − ⅓ (Σ_μ K_μμ)². -/
noncomputable def brk30 (K : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ μ, ∑ ν, K μ ν ^ 2 - 1 / 3 * (∑ μ, K μ μ) ^ 2

/-- The mean of f over all directions of space: the mean over the unit ball of f at the direction x/|x| (in polar
coordinates, the mean over the unit sphere). -/
noncomputable def dmean (f : Sp → ℝ) : ℝ :=
  (∫ x in Metric.ball (0 : Sp) 1, f (‖x‖⁻¹ • x)) / (volume (Metric.ball (0 : Sp) 1)).toReal

/-- Leg 40's `t9err` with x₄ = it, the energy components of the earlier paper (γ′ for γ):
(Σ_αβ ∂γ′_αβ/∂x_μ ∂γ′_αβ/∂x_σ − ½ δ_μσ Σ_αβλ (∂γ′_αβ/∂x_λ)²)/4ϰ, at y. -/
noncomputable def t9errx (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ) (μ σ : Fin 4) (y : Pt) : ℂ :=
  (∑ α, ∑ β, pdx (fun z => Γ z α β) μ y * pdx (fun z => Γ z α β) σ y
    - 1 / 2 * (delta μ σ : ℂ) * ∑ α, ∑ β, ∑ l, pdx (fun z => Γ z α β) l y ^ 2) / (4 * (κ : ℂ))

/-- The wave along the x₁-axis, a function of t − x₁, with γ′₂₂ = g₂₂, γ′₂₃ = γ′₃₂ = g₂₃, γ′₃₃ = g₃₃ and all other
components 0. -/
noncomputable def wave3 (g22 g23 g33 : ℝ → ℂ) : Pt → Matrix (Fin 4) (Fin 4) ℂ :=
  fun z => !![0, 0, 0, 0;
              0, g22 (z 3 - z 0), g23 (z 3 - z 0), 0;
              0, g23 (z 3 - z 0), g33 (z 3 - z 0), 0;
              0, 0, 0, 0]

/-- Σ_μν A²_μν − 2 Σ_μστ A_μσ A_μτ α_σ α_τ + (Σ_ϱσ A_ϱσ α_ϱ α_σ)²: for symmetric A and unit α the square of the norm of
PAP, P = 1 − ααᵀ, and A₂₂² + 2A₂₃² + A₃₃² (the bracket of the earlier paper's (20)) at α = (1, 0, 0). -/
noncomputable def ext20 (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, A μ ν ^ 2 - 2 * ∑ μ, ∑ σ, ∑ τ, A μ σ * A μ τ * α σ * α τ + (∑ ϱ, ∑ σ, A ϱ σ * α ϱ * α σ) ^ 2

end Einstein1918.Gravitationswellen
