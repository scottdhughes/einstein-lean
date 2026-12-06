import EinsteinFormal.Energiesatz1918.Defs53b

/-!
# Definitions: *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), § 5 and the empty B, leg 54

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 448–459. § 5, p. 458, (22),
(24), (25), and pp. 451–452, "Denkt man sich beispielsweise das Innere von B ebenfalls leer …", as printed.

* The surface integral of (24) on the boundary of a box [a, b] ⊂ ℝ³, faces parametrized as in Mathlib's divergence
  theorem (`Fin.insertNth`): `faceInt`, `faceSum24` (∫(𝔉₁ cos nx₁ + 𝔉₂ cos nx₂ + 𝔉₃ cos nx₃) dS: on a box, cos nx_i is
  +1 on the face x_i = b_i, −1 on x_i = a_i, 0 on the other faces), and `faceSum24pr`, the row as printed, with
  "𝔉₃ cos nx₂" in the third term; `cube3 L` = [−L, L]³.
* `rad3 x` = r = √(x₁² + x₂² + x₃²); `g11a α`, the field of a mass point in first approximation, (11a) of *Über
  Gravitationswellen* (Sitzungsberichte 1918, p. 158, "die zuerst von De Sitter angegebenen Werte"), with the real time:
  g₄₄ = 1 − α/r, g₁₁ = g₂₂ = g₃₃ = −1 − α/r, α = ϰM/4π, so g₄₄ is (22). It is (14) of the 1916 approximation paper
  (p. 692) with the sign of that row's 44 entry as the 1918 paper prints it (leg 45). `g22f α`, (22) with the Galilean
  spatial part; `f11a`, the closed form of 𝔉_i/x_i for `g11a`.
* The empty B: `etaG` (the Galilean values, diag(−1, −1, −1, 1)); `gPull F` (the field of the Galilean world in the
  coordinates y, where x = F(y): Σ_α η_αα ∂F^α/∂y_μ ∂F^α/∂y_ν); `spat3 y` = (y₁, y₂, y₃); `shear φ`, the chart
  x₁ = ξ₁ + φ(ξ₁, ξ₂, ξ₃), x₂ = ξ₂, x₃ = ξ₃, x₄ = ξ₄; `pd3 f i ξ` = ∂f/∂ξ_i; `dens451 κ φ ξ`, the closed form of 𝔘⁴₄
  in that chart, (φ₁₁φ₂₂ + φ₁₁φ₃₃ − φ₁₂² − φ₁₃²)/(2ϰ(1 + φ₁)).
-/

namespace Einstein1918.Energiesatz

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt pd)

/-- ∫ over the face {x_i = c} of the box [a, b] of f, the face parametrized by the other two coordinates. -/
noncomputable def faceInt (f : (Fin 3 → ℝ) → ℝ) (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ) : ℝ :=
  ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth c x)

/-- The surface integral of (24), ∫(𝔉₁ cos nx₁ + 𝔉₂ cos nx₂ + 𝔉₃ cos nx₃) dS, over the boundary of the box [a, b]
(`F i` is 𝔉_{i+1} as a function of the spatial point): Σ_i (∫_{x_i = b_i} 𝔉_i − ∫_{x_i = a_i} 𝔉_i). -/
noncomputable def faceSum24 (F : Fin 3 → (Fin 3 → ℝ) → ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i, (faceInt (F i) a b i (b i) - faceInt (F i) a b i (a i))

/-- The same row as printed, "𝔉₃ cos nx₂" in the third term: 𝔉₃ is taken on the faces x₂ = b₂, a₂. -/
noncomputable def faceSum24pr (F : Fin 3 → (Fin 3 → ℝ) → ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  (faceInt (F 0) a b 0 (b 0) - faceInt (F 0) a b 0 (a 0)) + (faceInt (F 1) a b 1 (b 1) - faceInt (F 1) a b 1 (a 1))
    + (faceInt (F 2) a b 1 (b 1) - faceInt (F 2) a b 1 (a 1))

/-- The cube [−L, L]³. -/
def cube3 (L : ℝ) : Set (Fin 3 → ℝ) := Set.Icc (fun _ => -L) (fun _ => L)

/-- r = √(x₁² + x₂² + x₃²). -/
noncomputable def rad3 (x : Pt) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- The field of a mass point in first approximation, (11a) of *Über Gravitationswellen* (1918, p. 158) with the real
time: g₁₁ = g₂₂ = g₃₃ = −1 − α/r, g₄₄ = 1 − α/r (α = ϰM/4π; g₄₄ is (22)). -/
noncomputable def g11a (α : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(1 + α / rad3 x), -(1 + α / rad3 x), -(1 + α / rad3 x), 1 - α / rad3 x]

/-- (22) with the Galilean spatial part: g₁₁ = g₂₂ = g₃₃ = −1, g₄₄ = 1 − α/r. -/
noncomputable def g22f (α : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, -1, -1, 1 - α / rad3 x]

/-- The closed form of 𝔉_i/x_i for `g11a`: −(α/(ϰ r³)) √((r − α)/(r + α)). -/
noncomputable def f11a (κ α r : ℝ) : ℝ := -(α / (κ * r ^ 3)) * Real.sqrt ((r - α) / (r + α))

/-- The Galilean values of the g_μν, diag(−1, −1, −1, 1). -/
def etaG : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, -1, -1, 1]

/-- The field of the Galilean world in the coordinates y, where the Galilean coordinates are x = F(y):
g_μν(y) = Σ_α η_αα ∂F^α/∂y_μ ∂F^α/∂y_ν. -/
noncomputable def gPull (F : Pt → Pt) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ∑ α, etaG α α * pd (fun z => F z α) μ y * pd (fun z => F z α) ν y

/-- The spatial part (y₁, y₂, y₃) of a point. -/
def spat3 (y : Pt) : Fin 3 → ℝ := fun i => y (Fin.castSucc i)

/-- The chart of the empty B: x₁ = ξ₁ + φ(ξ₁, ξ₂, ξ₃), x₂ = ξ₂, x₃ = ξ₃, x₄ = ξ₄. -/
def shear (φ : (Fin 3 → ℝ) → ℝ) (y : Pt) : Pt := ![y 0 + φ (spat3 y), y 1, y 2, y 3]

/-- ∂f/∂ξ_i at ξ. -/
noncomputable def pd3 (f : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (ξ : Fin 3 → ℝ) : ℝ := fderiv ℝ f ξ (Pi.single i 1)

/-- 𝔘⁴₄ of the empty world in the chart `shear φ`, in closed form:
(φ₁₁φ₂₂ + φ₁₁φ₃₃ − φ₁₂² − φ₁₃²)/(2ϰ(1 + φ₁)), φ_i = ∂φ/∂ξ_i. -/
noncomputable def dens451 (κ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (ξ : Fin 3 → ℝ) : ℝ :=
  (pd3 (pd3 φ 0) 0 ξ * pd3 (pd3 φ 1) 1 ξ + pd3 (pd3 φ 0) 0 ξ * pd3 (pd3 φ 2) 2 ξ - pd3 (pd3 φ 0) 1 ξ ^ 2
    - pd3 (pd3 φ 0) 2 ξ ^ 2) / (2 * κ * (1 + pd3 φ 0 ξ))

end Einstein1918.Energiesatz
