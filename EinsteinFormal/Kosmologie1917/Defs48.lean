import EinsteinFormal.Grundlage1916.Defs37

/-!
# Definitions for *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), §§ 1–2

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1917, 142–152 (session of 8 February
1917); the introduction, § 1 "Die Newtonsche Theorie" and § 2 "Die Grenzbedingungen gemäß der allgemeinen
Relativitätstheorie" to the end of p. 147, the displays as printed.

The layer is that of the Grundlage legs 21–38. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a
field of fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; Δ is leg 37's `lap3` (∂²/∂x₁² + ∂²/∂x₂² +
∂²/∂x₃²); r = √(x₁² + x₂² + x₃²) is leg 8's `Einstein1915.Nov18.rr`; √−g is leg 27's `sqrtg`; T^{αβ} of (58) of the
Grundlage is leg 35's `T58`; the constant field diag(−1, −1, −1, 1) is leg 25's `flatMetric`.

* `lhs2 lam φ y` is the left side of (2), Δφ − λφ, at y, `lam` for λ.
* `phi3 K lam ρ₀` is the constant of (3), −(4πK/λ) ρ₀.
* `radSol K c p r` is 4πKc r^{2−p}/((2−p)(3−p)), with Lean's real power `Real.rpow`: for p ≠ 2, 3 a radial solution
  of (1) for the density c r^{−p} off the centre (`Eq1`); the others add a + b/r.
* `boltz ρc β φc φ x` is ρ_c exp(−β(φ(x) − φ_c)): Boltzmann's density in the potential φ, ρ_c where φ = φ_c.
* `gIso A B` is the field g = diag(−A, −A, −A, B) of p. 145, for fields A and B.
* `ds5 g y dx` is the right side of (5), Σ g_μν dx_μ dx_ν at y, summed over μ and ν.
* `P4 g m y u μ` is (4), m √−g Σ_α g_μα u_α at y, for the components u = dx/ds there.
* `uIso a b v` is (v₁, v₂, v₃, 1)/√(b − a(v₁² + v₂² + v₃²)): the components dx/ds of a point with dx_i/dx₄ = v_i
  where g = diag(−a, −a, −a, b).
* `T5b ρ u μ ν` is the right side of the second (5) of p. 146, ρ u_μ u_ν, for the density ρ and the components
  u = dx/ds at a point.

(Lean's x₃ is Einstein's x₄ throughout.)
-/

namespace Einstein1917.Kosmologie

open Matrix Finset
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (lap3 sqrtg)

/-- The left side of (2), p. 144, "Δφ − λφ", at y, `lam` for λ. -/
noncomputable def lhs2 (lam : ℝ) (φ : Pt → ℝ) (y : Pt) : ℝ := lap3 φ y - lam * φ y

/-- (3), p. 144, "φ = −(4πK/λ) ρ₀". -/
noncomputable def phi3 (K lam ρ₀ : ℝ) : ℝ := -(4 * Real.pi * K / lam) * ρ₀

/-- 4πKc r^{2−p}/((2−p)(3−p)) (`Real.rpow`): a radial solution of (1) for the density c r^{−p}, p ≠ 2, 3. -/
noncomputable def radSol (K c p r : ℝ) : ℝ := 4 * Real.pi * K * c * r ^ (2 - p) / ((2 - p) * (3 - p))

/-- ρ_c exp(−β(φ(x) − φ_c)): Boltzmann's density in the potential φ, ρ_c where φ = φ_c. -/
noncomputable def boltz (ρc β φc : ℝ) (φ : Pt → ℝ) (x : Pt) : ℝ := ρc * Real.exp (-β * (φ x - φc))

/-- The field of p. 145, "ds² = −A(dx₁² + dx₂² + dx₃²) + B dx₄²": g = diag(−A, −A, −A, B). -/
noncomputable def gIso (A B : Pt → ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.diagonal ![-A z, -A z, -A z, B z]

/-- The right side of (5), p. 145, "ds² = g_μν dx_μ dx_ν", at y, summed over μ and ν. -/
noncomputable def ds5 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (dx : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, g y μ ν * dx μ * dx ν

/-- (4), p. 145, "m √−g g_μα dx_α/ds", at y, summed over α, for the components u = dx/ds. -/
noncomputable def P4 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (m : ℝ) (y : Pt) (u : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  m * sqrtg g y * ∑ α, g y μ α * u α

/-- (v₁, v₂, v₃, 1)/√(b − a(v₁² + v₂² + v₃²)): dx/ds for dx_i/dx₄ = v_i where g = diag(−a, −a, −a, b). -/
noncomputable def uIso (a b : ℝ) (v : Fin 3 → ℝ) : Fin 4 → ℝ :=
  let s := Real.sqrt (b - a * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))
  ![v 0 / s, v 1 / s, v 2 / s, 1 / s]

/-- The second (5), p. 146, "T^μν = ρ dx_μ/ds dx_ν/ds", for the density ρ and the components u = dx/ds. -/
def T5b (ρ : ℝ) (u : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := ρ * u μ * u ν

end Einstein1917.Kosmologie
