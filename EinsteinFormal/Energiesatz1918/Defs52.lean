import EinsteinFormal.Grundlage1916.Defs31

/-!
# Definitions for *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), § 4 and the Nachtrag

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 448–459 (session of 16 May
1918); § 4 "Die Energie der sphärischen Welt", pp. 455–457, and the "Nachtrag zur Korrektur", pp. 458–459, the displays
as printed.

The layer is that of the Grundlage legs 21–38: a point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a
field of fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; g^{μν} is leg 24's `gup`; {μν, τ} is leg 25's
`chr23 g μ ν τ y`; √−g is leg 27's `sqrtg`; ∂/∂x_c is `pd`. The jet of (19a) uses leg 3's `ΓJ` (Γ^σ_μν = −{μν, σ}
from g^{μν} and g^{μν}_c).

The paper does not define 𝔊*: (19) and (19a) take it from the 1916 paper ("Gleichung (20 l. c.)", p. 456), whose
footnote 2 on p. 1113 gives 𝔊* = √−g g^{μν}[{μα, β}{νβ, α} − {μν, α}{αβ, β}], G being fixed on that page "bis auf einen
konstanten Faktor". Here 𝔊* is that bracket times 1/ϰ plus the λ-term 2λ√−g/ϰ: with these (18) and (19a) hold as printed
(`Eq18`, `Eq19a`), and (20) and (21) check the normalization independently.

* `dl a b` is δ^a_b.
* `Pbr g y` is the bracket of the 1916 footnote, g^{μν}({μα, β}{νβ, α} − {μν, α}{αβ, β}), summed over μ, ν, α, β.
* `GstarP κ g y` = (1/ϰ)√−g `Pbr`, `GstarL κ lam g y` = (2λ/ϰ)√−g, `Gstar` their sum, 𝔊*.
* `gf g y μ ν` is 𝔤^{μν} = g^{μν}√−g and `gfd g σ y μ ν` is 𝔤^{μν}_σ = ∂(g^{μν}√−g)/∂x_σ (p. 456).
* `dG19a κ g y μ ν α` is the right side of (19a) at y.
* `t19 κ lam g α σ y` is 𝔱^α_σ of (19) with (19a) substituted for ∂𝔊*/∂𝔤^{μν}_α; `t1` and `t2` are its parts from the
  λ-term and from the bracket, the (𝔱^ν_σ)₁ and (𝔱^ν_σ)₂ of (16).
* `Tfr g u ρ₀ ν σ y` is 𝔗^ν_σ = √−g g_σα (dx_α/ds)(dx_ν/ds) ρ₀ (p. 456) with u for dx/ds; `U16` is (16).
* The jet in the variables 𝔤^{μν} (`A`) and 𝔤^{μν}_α (`B α μ ν`): `sJ A` = √(−|𝔤^{μν}|) (= √−g, since |𝔤^{μν}| = g),
  `GJ A` = g^{μν}, `DJ A B` = g^{μν}_c, `chrJ` = {μν, α}, `PJ`, `GsJ` = 𝔊*, `rhs19aJ` the right side of (19a).
  `gfM g y` and `gfdJ g y` are the jet of the field g at y.
* `gPol R` is (7) with (8): x₁ = ϑ₁, x₂ = ϑ₂, x₃ = ϑ₃, x₄ = t. `sgPol R x` is R³ sin²ϑ₁ sin ϑ₂ (p. 457).
* `wN R x` is 1 + (x₁² + x₂² + x₃²)/(4R²); `gNach R` is the line element of the Nachtrag (p. 459).
* `uRest` is dx/ds = (0, 0, 0, 1) of matter at rest where g₄₄ = 1.
* `arr17`, `arr18`, `arr20` are the arrays (17), (18), (20), the entry in row σ and column ν ("wobei jede Kolonne zu
  einem Wert von ν, jede Zeile zu einem Wert von σ gehört", p. 456); `Upol` is (16) assembled from them.
* `Ipol f t` is ∫ f dϑ₁ dϑ₂ dϑ₃ over the ranges (8) at time t; `J4pol` is J₄ of p. 457, `Ipol` of 𝔘⁴₄.
* `pt3 ξ t` is the point (ξ₁, ξ₂, ξ₃, t); `JN S f t` is ∫ f(ξ, t) dξ₁dξ₂dξ₃ over S ⊆ ℝ³; `ball3 r` is ξ² < r².
* `stPhi R` is the stereographic projection of the sphere u₁² + u₂² + u₃² + u₄² = R² from (0, 0, 0, R) onto the
  hyperplane u₄ = −R, as the map from the hyperplane to the sphere; `pole R` is (0, 0, 0, R).
* `rotA t`, `rotB t` are the rotations by tπ in the (x₁, x₂) and (x₂, x₃) planes; `subA`, `subB` are the two
  substitutions of p. 459; `ext4 M` is M on x₁, x₂, x₃ with x₄ fixed.
-/

namespace Einstein1918.Energiesatz

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt pd ΓJ)
open Einstein1916.Grundlage (gup sqrtg chr23)

/-- δ^a_b: 1 if a = b, else 0. -/
def dl (a b : Fin 4) : ℝ := if a = b then 1 else 0

/-- The bracket of the 1916 paper's footnote (SB 1916, p. 1113), "𝔊* = √−g g^{μν}[{μα, β}{νβ, α} − {μν, α}{αβ, β}]",
without its √−g: g^{μν}({μα, β}{νβ, α} − {μν, α}{αβ, β}) at y, summed over μ, ν, α, β. -/
noncomputable def Pbr (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ :=
  ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g y) μ ν *
    (chr23 g μ α β y * chr23 g ν β α y - chr23 g μ ν α y * chr23 g α β β y)

/-- The bracket part of 𝔊*, (1/ϰ)√−g g^{μν}({μα, β}{νβ, α} − {μν, α}{αβ, β}). -/
noncomputable def GstarP (κ : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ := 1 / κ * (sqrtg g y * Pbr g y)

/-- The λ-term of 𝔊*, (2λ/ϰ)√−g. -/
noncomputable def GstarL (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ := 2 * lam / κ * sqrtg g y

/-- 𝔊* of (19) and (19a), p. 456. -/
noncomputable def Gstar (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ := GstarP κ g y + GstarL κ lam g y

/-- 𝔤^{μν} = g^{μν}√−g, p. 456: "die Größen g^{μν}√−g = 𝔤^{μν}". -/
noncomputable def gf (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) : ℝ := sqrtg g y * gup (g y) μ ν

/-- 𝔤^{μν}_σ = ∂/∂x_σ (g^{μν}√−g), p. 456, at y. -/
noncomputable def gfd (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ : Fin 4) (y : Pt) (μ ν : Fin 4) : ℝ :=
  pd (fun z => gf g z μ ν) σ y

/-- The right side of (19a), p. 456, at y: "(1/2ϰ)({μβ, β} δ^α_ν + {νβ, β} δ^α_μ) − (1/ϰ){μν, α}", summed over β. -/
noncomputable def dG19a (κ : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν α : Fin 4) : ℝ :=
  1 / (2 * κ) * ((∑ β, chr23 g μ β β y) * dl α ν + (∑ β, chr23 g ν β β y) * dl α μ) - 1 / κ * chr23 g μ ν α y

/-- 𝔱^α_σ of (19), p. 456, "𝔱^α_σ = ½(𝔊* δ^α_σ − ∂𝔊*/∂𝔤^{μν}_α 𝔤^{μν}_σ)", summed over μ and ν, with the right side
of (19a) for ∂𝔊*/∂𝔤^{μν}_α (`Eq19a`). The upper index first. -/
noncomputable def t19 (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α σ : Fin 4) (y : Pt) : ℝ :=
  1 / 2 * (Gstar κ lam g y * dl α σ - ∑ μ, ∑ ν, dG19a κ g y μ ν α * gfd g σ y μ ν)

/-- (𝔱^ν_σ)₁ of (16), "die (𝔱^ν_σ)₁ dem λ-Gliede entsprechen": the part of (19) from the λ-term of 𝔊*, which has no
𝔤^{μν}_α in it. -/
noncomputable def t1 (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ν σ : Fin 4) (y : Pt) : ℝ :=
  1 / 2 * (GstarL κ lam g y * dl ν σ)

/-- (𝔱^ν_σ)₂ of (16), "die (𝔱^ν_σ)₂ Funktionen der g^{μν}_σ sind": the part of (19) from the bracket of 𝔊*, with
(19a) substituted. -/
noncomputable def t2 (κ : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ν σ : Fin 4) (y : Pt) : ℝ :=
  1 / 2 * (GstarP κ g y * dl ν σ - ∑ μ, ∑ ρ, dG19a κ g y μ ρ ν * gfd g σ y μ ρ)

/-- 𝔗^ν_σ of p. 456, "𝔗^ν_σ = √−g g_σα (dx_α/ds)(dx_ν/ds) ρ₀", summed over α, with u for dx/ds. -/
noncomputable def Tfr (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) (ρ₀ : ℝ) (ν σ : Fin 4) (y : Pt) : ℝ :=
  sqrtg g y * (∑ α, g y σ α * u α) * u ν * ρ₀

/-- (16), p. 455, "𝔘^ν_σ = 𝔗^ν_σ + (𝔱^ν_σ)₁ + (𝔱^ν_σ)₂". -/
noncomputable def U16 (κ lam ρ₀ : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) (ν σ : Fin 4) (y : Pt) : ℝ :=
  Tfr g u ρ₀ ν σ y + t1 κ lam g ν σ y + t2 κ g ν σ y

/-! ## The jet of (19a): 𝔊* as a function of the 𝔤^{μν} and the 𝔤^{μν}_α -/

/-- √−g from the 𝔤^{μν}: |𝔤^{μν}| = (√−g)⁴/g = g, so √−g = √(−|𝔤^{μν}|). -/
noncomputable def sJ (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := Real.sqrt (-A.det)

/-- g^{μν} = 𝔤^{μν}/√−g. -/
noncomputable def GJ (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ := (sJ A)⁻¹ • A

/-- g^{μν}_c from the 𝔤^{μν}_c: inverting 𝔤^{μν}_c = √−g(g^{μν}_c − ½ g^{μν} g_ρτ g^{ρτ}_c),
g^{μν}_c = (1/√−g)(𝔤^{μν}_c − ½ g^{μν} g_ρτ 𝔤^{ρτ}_c). -/
noncomputable def DJ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (c μ ν : Fin 4) : ℝ :=
  (sJ A)⁻¹ * (B c μ ν - 1 / 2 * GJ A μ ν * ∑ ρ, ∑ τ, (GJ A)⁻¹ ρ τ * B c ρ τ)

/-- {μν, α} at the 𝔤-jet (leg 3's Γ^α_μν = −{μν, α}). -/
noncomputable def chrJ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν α : Fin 4) : ℝ :=
  -ΓJ (GJ A) (DJ A B) μ ν α

/-- The bracket of the 1916 footnote at the 𝔤-jet. -/
noncomputable def PJ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, ∑ α, ∑ β, GJ A μ ν * (chrJ A B μ α β * chrJ A B ν β α - chrJ A B μ ν α * chrJ A B α β β)

/-- 𝔊* as a function of the 𝔤^{μν} and 𝔤^{μν}_α. -/
noncomputable def GsJ (κ lam : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  1 / κ * (sJ A * PJ A B) + 2 * lam / κ * sJ A

/-- The right side of (19a) at the 𝔤-jet. -/
noncomputable def rhs19aJ (κ : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν α : Fin 4) : ℝ :=
  1 / (2 * κ) * ((∑ β, chrJ A B μ β β) * dl α ν + (∑ β, chrJ A B ν β β) * dl α μ) - 1 / κ * chrJ A B μ ν α

/-- The 𝔤^{μν} of the field g at y, as a matrix. -/
noncomputable def gfM (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (gf g y)

/-- The 𝔤^{μν}_c of the field g at y, `gfdJ g y c μ ν`. -/
noncomputable def gfdJ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun c μ ν => gfd g c y μ ν

/-! ## The two charts -/

/-- (7), p. 452, with (8), p. 453: "ds² = dt² − R²[dϑ₁² + sin²ϑ₁ dϑ₂² + sin²ϑ₁ sin²ϑ₂ dϑ₃²]", x₁ = ϑ₁, x₂ = ϑ₂,
x₃ = ϑ₃, x₄ = t. -/
noncomputable def gPol (R : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-R ^ 2, -R ^ 2 * Real.sin (x 0) ^ 2, -R ^ 2 * Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2, 1]

/-- p. 457, "√−g = R³ sin²ϑ₁ sin ϑ₂". -/
noncomputable def sgPol (R : ℝ) (x : Pt) : ℝ := R ^ 3 * Real.sin (x 0) ^ 2 * Real.sin (x 1)

/-- The bracket of the Nachtrag's line element, 1 + (1/4R²)(x₁² + x₂² + x₃²). -/
noncomputable def wN (R : ℝ) (x : Pt) : ℝ := 1 + 1 / (4 * R ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- The line element of the Nachtrag, p. 459, "ds² = dx₄² − (dx₁² + dx₂² + dx₃²)/[1 + (1/4R²)(x₁² + x₂² + x₃²)]²". -/
noncomputable def gNach (R : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1 / wN R x ^ 2, -1 / wN R x ^ 2, -1 / wN R x ^ 2, 1]

/-- dx_ν/ds of matter at rest, x₁, x₂, x₃ constant and ds = dx₄. -/
def uRest : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- (17), p. 456, the array of the 𝔗^ν_σ, with s for √−g. -/
def arr17 (ρ₀ s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, ρ₀ * s]

/-- (18), p. 456, the array of ϰ(𝔱^ν_σ)₁, with s for √−g. -/
def arr18 (lam s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam * s, 0, 0, 0; 0, lam * s, 0, 0; 0, 0, lam * s, 0; 0, 0, 0, lam * s]

/-- (20), p. 456, the array of (ϰ/R)(𝔱^ν_σ)₂, the entry in row σ and column ν. -/
noncomputable def arr20 (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos (x 0) ^ 2 * Real.sin (x 1), 0, 0, 0;
     Real.sin (x 0) * Real.cos (x 0) * Real.cos (x 1), -(Real.cos (x 0) ^ 2 * Real.sin (x 1)), 0, 0;
     0, 0, -(Real.cos (x 0) ^ 2 * Real.sin (x 1)), 0;
     0, 0, 0, -(Real.cos (x 0) ^ 2 * Real.sin (x 1))]

/-- 𝔘^ν_σ from (17), (18), (20) by (16), "Aus (17), (18) und (20) folgen mit Rücksicht auf (16) die
Energiekomponenten 𝔘^ν_σ" (p. 456), the entry in row σ and column ν, with √−g = R³ sin²ϑ₁ sin ϑ₂. -/
noncomputable def Upol (κ lam ρ₀ R : ℝ) (x : Pt) (σ ν : Fin 4) : ℝ :=
  arr17 ρ₀ (sgPol R x) σ ν + 1 / κ * arr18 lam (sgPol R x) σ ν + R / κ * arr20 x σ ν

/-- ∫ f dϑ₁ dϑ₂ dϑ₃ at time t over the ranges (8): ϑ₁ and ϑ₂ from 0 to π, ϑ₃ from 0 to 2π. -/
noncomputable def Ipol (f : Pt → ℝ) (t : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..Real.pi, ∫ b in (0 : ℝ)..Real.pi, ∫ c in (0 : ℝ)..(2 * Real.pi), f ![a, b, c, t]

/-- J₄ of p. 457 for the field (7) at time t: ∫ 𝔘⁴₄ dϑ₁ dϑ₂ dϑ₃ over the ranges (8). -/
noncomputable def J4pol (κ lam ρ₀ R t : ℝ) : ℝ := Ipol (U16 κ lam ρ₀ (gPol R) uRest 3 3) t

/-- The point (ξ₁, ξ₂, ξ₃, t). -/
def pt3 (ξ : Fin 3 → ℝ) (t : ℝ) : Pt := ![ξ 0, ξ 1, ξ 2, t]

/-- ∫ f(ξ₁, ξ₂, ξ₃, t) dξ₁ dξ₂ dξ₃ over S ⊆ ℝ³ (Lebesgue measure). -/
noncomputable def JN (S : Set (Fin 3 → ℝ)) (f : Pt → ℝ) (t : ℝ) : ℝ := ∫ ξ in S, f (pt3 ξ t)

/-- The ball ξ₁² + ξ₂² + ξ₃² < r². -/
def ball3 (r : ℝ) : Set (Fin 3 → ℝ) := {ξ | ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 < r ^ 2}

/-- The stereographic projection of the sphere u₁² + u₂² + u₃² + u₄² = R² from (0, 0, 0, R) onto the hyperplane
u₄ = −R, as the map from the hyperplane to the sphere: ξ ↦ (4R²ξ, R(ξ² − 4R²))/(4R² + ξ²). -/
noncomputable def stPhi (R : ℝ) (ξ : Fin 3 → ℝ) : Fin 4 → ℝ :=
  let q := ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2
  ![4 * R ^ 2 * ξ 0 / (4 * R ^ 2 + q), 4 * R ^ 2 * ξ 1 / (4 * R ^ 2 + q), 4 * R ^ 2 * ξ 2 / (4 * R ^ 2 + q),
    R * (q - 4 * R ^ 2) / (4 * R ^ 2 + q)]

/-- The centre of projection (0, 0, 0, R). -/
def pole (R : ℝ) : Fin 4 → ℝ := ![0, 0, 0, R]

/-- u₁² + u₂² + u₃² + u₄². -/
def sq4 (u : Fin 4 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2

/-- The rotation by tπ in the (x₁, x₂) plane. -/
noncomputable def rotA (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos (t * Real.pi), -Real.sin (t * Real.pi), 0; Real.sin (t * Real.pi), Real.cos (t * Real.pi), 0; 0, 0, 1]

/-- The rotation by tπ in the (x₂, x₃) plane. -/
noncomputable def rotB (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos (t * Real.pi), -Real.sin (t * Real.pi); 0, Real.sin (t * Real.pi), Real.cos (t * Real.pi)]

/-- The first substitution of p. 459, x′₁ = −x₁, x′₂ = −x₂, x′₃ = x₃. -/
def subA : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

/-- The second substitution of p. 459, x′₁ = x₁, x′₂ = −x₂, x′₃ = −x₃. -/
def subB : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

/-- M acting on x₁, x₂, x₃, with x₄ fixed. -/
def ext4 (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![M 0 0, M 0 1, M 0 2, 0; M 1 0, M 1 1, M 1 2, 0; M 2 0, M 2 1, M 2 2, 0; 0, 0, 0, 1]

end Einstein1918.Energiesatz
