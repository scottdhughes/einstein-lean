import EinsteinFormal.Kosmologie1917.Defs49

/-!
# Definitions for *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), §§ 4–5

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1917, 142–152 (session of 8 February
1917); § 4 "Über ein an den Feldgleichungen der Gravitation anzubringendes Zusatzglied", pp. 150–151, and § 5
"Durchführung der Rechnung. Ergebnis", pp. 151–152, the displays as printed.

The layer is that of the Grundlage legs 21–38 and of legs 48–49: a point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's
1, 2, 3, 4); {μν, α} is leg 25's `chr23 g μ ν α y`, [μν, α] is `br g μ ν α y`; the R_μν and S_μν of (44) of the
Grundlage are leg 28's `R44` and `S44`; `sd`, `hE`, `gE`, `T6`, `rho2`, `sumSq`, `gam11` are leg 49's.

* `G13 g y μ ν` is the second row of (13) at y, `R44 + S44`, summed over α and β.
* `lowM g T μ ν` is T_μν = g_μα g_νβ T^αβ for arrays g and T; `scalM g T` is T = g_αβ T^αβ; `rhsM κ g T μ ν` is
  −ϰ(T_μν − ½ g_μν T).
* `Alg13a κ lam G g T` is (13a) for arrays G, g, T. `Field13 κ g T y` and `Field13a κ lam g T y` are (13) and (13a) for
  the field g at y and the contravariant array T.
* `AlgEin κ c G g T` is G_μν − ½ g_μν (S + c) = −ϰ T_μν, S = g^αβ G_αβ the scalar.
* `mixF g C α σ z` is the mixed tensor T^α_σ = C^αβ g_βσ of the field C of contravariant arrays: the T of `Eq57`.
* `house p q ξ` is the reflection of ℝ⁴ in the hyperplane orthogonal to p − q (ξ itself if p = q).
* `arr151` is the array of p. 151. `G151 g y μ ν` is the row after it, with the brackets of the first kind.
* `Rel14a`, `Rel14b` are the two rows before (14); `Rel14` is (14).
* `vol152 R` is 2π²R³; `volInt R` is twice the integral of √(det γ) over the ball ρ² < R², one sheet of (10) for each
  sign of ξ₄.
* `M15a`, `M15b`, `M15c` are the three members of (15) after M, as printed; `M15d` is π²√(32/(ϰ³ρ)).
* `gDust`, `uDust`, `rhoDust` are the field g = x₄⁴ diag(−1, −1, −1, 1), the velocity u⁴ = x₄⁻² and the density
  12/(ϰ x₄⁶).
-/

namespace Einstein1917.Kosmologie

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 br)
open Einstein1916.Grundlage (R44 S44 gup sqrtg)

/-- G_μν of (13), p. 150, the second row: "−∂/∂x_α {μν, α} + {μα, β}{νβ, α} + ∂² lg√−g/∂x_μ∂x_ν − {μν, α} ∂ lg√−g/∂x_α",
summed over α and β, at y; lg the natural logarithm. -/
noncomputable def G13 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) : ℝ := R44 g y μ ν + S44 g y μ ν

/-- T_μν = g_μα g_νβ T^αβ, summed over α and β. -/
def lowM (g T : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : ℝ := ∑ α, ∑ β, g μ α * g ν β * T α β

/-- T = g_αβ T^αβ, summed over α and β. -/
def scalM (g T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ∑ α, ∑ β, g α β * T α β

/-- The right side of (13) and (13a), −ϰ(T_μν − ½ g_μν T). -/
noncomputable def rhsM (κ : ℝ) (g T : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : ℝ :=
  -κ * (lowM g T μ ν - 1 / 2 * g μ ν * scalM g T)

/-- (13a), p. 151, for the arrays G, g, T (T contravariant), all μ, ν. -/
def Alg13a (κ lam : ℝ) (G g T : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ μ ν, G μ ν - lam * g μ ν = rhsM κ g T μ ν

/-- (13), p. 150, for the field g at y, T the contravariant array of the energy tensor there, all μ, ν. -/
def Field13 (κ : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Prop :=
  ∀ μ ν, G13 g y μ ν = rhsM κ (g y) T μ ν

/-- (13a), p. 151, for the field g at y, T the contravariant array of the energy tensor there, all μ, ν. -/
def Field13a (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Prop :=
  Alg13a κ lam (Matrix.of (G13 g y)) (g y) T

/-- G_μν − ½ g_μν (S + c) = −ϰ T_μν for the arrays G, g, T, with the scalar S = g^αβ G_αβ, all μ, ν. -/
noncomputable def AlgEin (κ c : ℝ) (G g T : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ μ ν, G μ ν - 1 / 2 * g μ ν * (∑ α, ∑ β, gup g α β * G α β + c) = -κ * lowM g T μ ν

/-- The mixed tensor T^α_σ = C^αβ g_βσ of a field C of contravariant arrays, summed over β. -/
def mixF (g C : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α σ : Fin 4) (z : Pt) : ℝ := ∑ β, C z α β * g z β σ

/-- The reflection of ℝ⁴ in the hyperplane orthogonal to p − q: ξ − 2 (ξ·v)/(v·v) v with v = p − q; ξ itself if p = q,
Lean's division by 0 giving 0. -/
noncomputable def house (p q ξ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => ξ i - 2 * (∑ j, ξ j * (p j - q j)) / (∑ j, (p j - q j) ^ 2) * (p i - q i)

/-- The array of p. 151. -/
def arr151 : Matrix (Fin 4) (Fin 4) ℝ := !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

/-- The row after the array of p. 151, "G_μν = ∂/∂x₁ [μν, 1] + ∂/∂x₂ [μν, 2] + ∂/∂x₃ [μν, 3] + ∂² lg√−g/∂x_μ∂x_ν", at y.
-/
noncomputable def G151 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) : ℝ :=
  pd (br g μ ν 0) 0 y + pd (br g μ ν 1) 1 y + pd (br g μ ν 2) 2 y + pd2 (fun z => Real.log (sqrtg g z)) μ ν y

/-- The first row before (14), p. 152, "−2/R² + λ = −ϰρ/2". -/
noncomputable def Rel14a (κ ρ lam R : ℝ) : Prop := -(2 / R ^ 2) + lam = -(κ * ρ / 2)

/-- The second row before (14), p. 152, "−λ = −ϰρ/2". -/
noncomputable def Rel14b (κ ρ lam : ℝ) : Prop := -lam = -(κ * ρ / 2)

/-- (14), p. 152, "λ = ϰρ/2 = 1/R²". -/
noncomputable def Rel14 (κ ρ lam R : ℝ) : Prop := lam = κ * ρ / 2 ∧ κ * ρ / 2 = 1 / R ^ 2

/-- The volume of p. 152, 2π²R³. -/
noncomputable def vol152 (R : ℝ) : ℝ := 2 * Real.pi ^ 2 * R ^ 3

/-- Twice the integral of √(det γ) of (11) over the ball ρ² < R² in the coordinates ξ₁, ξ₂, ξ₃, for the two sheets of
(10), ξ₄ > 0 and ξ₄ < 0, with the one formula of (11) on the coordinate ball for both inverse branches of the projection
(two charts). The equator ξ₄ = 0 is not counted. -/
noncomputable def volInt (R : ℝ) : ℝ :=
  2 * ∫ ξ in {ξ : Fin 3 → ℝ | rho2 ξ < R ^ 2}, Real.sqrt (Matrix.of (gam11 R ξ)).det

/-- The first member of (15) after M, "ρ · 2π²R³". -/
noncomputable def M15a (ρ R : ℝ) : ℝ := ρ * (2 * Real.pi ^ 2 * R ^ 3)

/-- The second member of (15), "4π² R/ϰ"; the raised dots of the print after R and ϰ are read as spacing marks. -/
noncomputable def M15b (κ R : ℝ) : ℝ := 4 * Real.pi ^ 2 * (R / κ)

/-- The third member of (15) as printed, "√(32π²)/√(ϰ³ρ)". -/
noncomputable def M15c (κ ρ : ℝ) : ℝ := Real.sqrt (32 * Real.pi ^ 2) / Real.sqrt (κ ^ 3 * ρ)

/-- π²√(32/(ϰ³ρ)). -/
noncomputable def M15d (κ ρ : ℝ) : ℝ := Real.pi ^ 2 * Real.sqrt (32 / (κ ^ 3 * ρ))

/-- The field g_μν = x₄⁴ diag(−1, −1, −1, 1), used for x₄ > 0. -/
noncomputable def gDust (z : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(z 3 ^ 4), -(z 3 ^ 4), -(z 3 ^ 4), z 3 ^ 4]

/-- The velocity u^μ = (0, 0, 0, x₄⁻²) at z. -/
noncomputable def uDust (z : Pt) : Fin 4 → ℝ := ![0, 0, 0, (z 3 ^ 2)⁻¹]

/-- The density 12/(ϰ x₄⁶) at z. -/
noncomputable def rhoDust (κ : ℝ) (z : Pt) : ℝ := 12 / (κ * z 3 ^ 6)

end Einstein1917.Kosmologie
