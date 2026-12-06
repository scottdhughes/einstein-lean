import EinsteinFormal.DeSitter1918.Defs56
import EinsteinFormal.Nov1915.Defs4

/-!
# Definitions: *Prinzipielles zur allgemeinen Relativitätstheorie* (1918), leg 57

A. Einstein, Annalen der Physik, 4. Folge, 55 (1918), 241–244 ('Eingegangen 6. März 1918'), every display (all on p.
243), as printed.

The layer is that of the 4 November 1915 legs for G_μν and of legs 48–50 and 56 for the fields: a point is `Pt` (Lean's
index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4). The page's abbreviation G_μν = Σ_στ g^{στ}(μσ, τν) is (12) of 4 November,
`Einstein1915.Nov4.ricci g μ ν x`, with (μσ, τν) the `riem` of (10) (i = μ, k = σ, l = τ, m = ν). The matter tensor
T_μν is covariant, a field `T μ ν x`, and T is its scalar Σ_ρσ g^{ρσ} T_ρσ, leg 4's `Einstein1915.Nov25.scal`.

* `Field1 κ g T x` is (1) at x for all μ, ν; `Field2 κ lam g T x` is (2).
* `T0` is the matter tensor that vanishes everywhere; `constG A` is the field with the constant value A.
* `lowT g T` is the covariant T_μν = g_μα g_νβ T^αβ (leg 50's `lowM`) of a field T of contravariant arrays.
* `fSt R c x` is 4R² cosh²(c x₄/R)/(1 + x₁² + x₂² + x₃²)², and `gSt R c` is the field −fSt (dx₁² + dx₂² + dx₃²) + c²
  dx₄²: de Sitter's world in a global time x₄ and stereographic coordinates x₁, x₂, x₃ of its spatial 3-sphere of radius
  R cosh(c x₄/R). It is not in the paper (CPAE 7, Doc. 4, note [16], and Doc. 5 concern de Sitter's solution; Klein's
  letter of 1918, CPAE 8, Doc. 566, its regularity).
* `inv57 x` is (x₁, x₂, x₃)/(x₁² + x₂² + x₃²), x₄ kept: the change between the two stereographic charts of the
  3-sphere.
-/

namespace Einstein1918.Prinzipielles

open Matrix
open Einstein1915.Nov4 (Pt ricci)

/-- (1), p. 243, "G_μν = −ϰ(T_μν − ½ g_μν T)", at x, for all μ, ν, with "zur Abkürzung G_μν = Σ_στ g^{στ}(μσ, τν)"
(`ricci`) and T = Σ_ρσ g^{ρσ} T_ρσ. -/
noncomputable def Field1 (κ : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) : Prop :=
  ∀ μ ν, ricci g μ ν x = -κ * (T μ ν x - 1 / 2 * g x μ ν * Einstein1915.Nov25.scal g T x)

/-- (2), p. 243, "G_μν − λ g_μν = −ϰ(T_μν − ½ g_μν T)", at x, for all μ, ν. -/
noncomputable def Field2 (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) :
    Prop :=
  ∀ μ ν, ricci g μ ν x - lam * g x μ ν = -κ * (T μ ν x - 1 / 2 * g x μ ν * Einstein1915.Nov25.scal g T x)

/-- "T_μν = 0 (für alle μ und ν)", everywhere. -/
def T0 : Fin 4 → Fin 4 → Pt → ℝ := fun _ _ _ => 0

/-- "g_μν = konst. (für alle μ und ν)": the field with the constant value A. -/
def constG (A : Matrix (Fin 4) (Fin 4) ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun _ => A

/-- The covariant T_μν = g_μα g_νβ T^αβ of a field of contravariant arrays T, at each point. -/
def lowT (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Pt → Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → Fin 4 → Pt → ℝ :=
  fun μ ν x => Einstein1917.Kosmologie.lowM (g x) (T x) μ ν

/-- 4R² cosh²(c x₄/R)/(1 + x₁² + x₂² + x₃²)². -/
noncomputable def fSt (R c : ℝ) (x : Pt) : ℝ :=
  4 * R ^ 2 * Real.cosh (c * x 3 / R) ^ 2 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2

/-- De Sitter's world, global time, stereographic space: diag(−fSt, −fSt, −fSt, c²). -/
noncomputable def gSt (R c : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-fSt R c x, -fSt R c x, -fSt R c x, c ^ 2]

/-- (x₁, x₂, x₃, x₄) ↦ (x₁/s, x₂/s, x₃/s, x₄), s = x₁² + x₂² + x₃². -/
noncomputable def inv57 (x : Pt) : Pt :=
  ![x 0 / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2), x 1 / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2), x 2 / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2), x 3]

end Einstein1918.Prinzipielles
