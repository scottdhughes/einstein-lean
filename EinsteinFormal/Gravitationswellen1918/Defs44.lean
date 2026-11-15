import EinsteinFormal.Gravitationswellen1918.Defs43

/-!
# Definitions for *Über Gravitationswellen* (1918), § 6

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167; § 6 "Antwort auf
einen von Hrn. Levi-Civita herrührenden Einwand", pp. 166–167, the displays as printed.

The layer is that of legs 41–43 (`Defs41`–`Defs43`): a point of space-time is `Pt`, its fourth coordinate the real
time t, Einstein's x₄ = it; ∂/∂x_c is `pdx` ((1/i) ∂/∂t for c = 4), ∂/∂t is `pdc _ 3`, d/dx₄ of a function of the time
is `dx4`. The box is leg 31's: the point with space coordinates y ∈ [a, b] ⊆ ℝ³ at the time s is `Fin.snoc y s`.

* `lhs35 Tm tm σ y` is the left side of (35), Σ_ν ∂(𝔗_σ^ν + 𝔱_σ^ν)/∂x_ν at y: `Tm σ ν` is 𝔗_σ^ν and `tm σ ν` is 𝔱_σ^ν
  (the lower index first, as in leg 43's `matEq`).
* `boxE F a b s` is ∫ F dV over the box [a, b] of space at the time s.
* `flux36 F a b s` is ∫_S Σ_k F^k cos(nx_k) dσ over the surface S of the box at the time s, with n the outward normal:
  cos(nx_k) is 1 on the face x_k = b_k, −1 on the face x_k = a_k and 0 on the four other faces; `F k` is F^k.
* `xiNT` is ξ = (x₁x₂, 0, 0, 0), for the substitution x = x′ + εξ(x′) of leg 39 (`shiftMap`).

Indices: Einstein's 1, 2, 3, 4 are Lean's 0, 1, 2, 3.
-/

namespace Einstein1918.Gravitationswellen

open MeasureTheory
open Einstein1915.Nov4 (Pt)

/-- The left side of (35), p. 166, Σ_ν ∂(𝔗_σ^ν + 𝔱_σ^ν)/∂x_ν with x₄ = it, at y. -/
noncomputable def lhs35 (Tm tm : Fin 4 → Fin 4 → Pt → ℂ) (σ : Fin 4) (y : Pt) : ℂ :=
  ∑ ν, pdx (fun z => Tm σ ν z + tm σ ν z) ν y

/-- ∫ F dV over the box [a, b] of space at the time s. -/
noncomputable def boxE (F : Pt → ℂ) (a b : Fin 3 → ℝ) (s : ℝ) : ℂ :=
  ∫ y in Set.Icc a b, F (Fin.snoc y s : Pt)

/-- ∫_S Σ_k F^k cos(nx_k) dσ over the surface S of the box [a, b] at the time s, n the outward normal: for each k the
integral of F^k over the face x_k = b_k minus that over the face x_k = a_k. -/
noncomputable def flux36 (F : Fin 3 → Pt → ℂ) (a b : Fin 3 → ℝ) (s : ℝ) : ℂ :=
  ∑ i : Fin 3, ((∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (Fin.snoc (i.insertNth (b i) z) s : Pt))
    - ∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (Fin.snoc (i.insertNth (a i) z) s : Pt))

/-- ξ = (x₁x₂, 0, 0, 0). -/
noncomputable def xiNT : Pt → Pt := fun z => ![z 0 * z 1, 0, 0, 0]

end Einstein1918.Gravitationswellen
