import EinsteinFormal.Grundlage1916.Defs23

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 8

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 8 "Einiges über den Fundamentaltensor der g_{μν}", pp. 786–790,
the displays as printed.

The layer is that of legs 21–23 (`Defs21.lean`–`Defs23.lean`): component arrays at a point, Lean's index 0, 1, 2, 3
for Einstein's 1, 2, 3, 4, a matrix `J` with `J σ ν` = ∂x'_σ/∂x_ν and `J⁻¹ ν σ` = ∂x_ν/∂x'_σ (Lean's `Matrix.inv`, the
zero matrix when det J = 0). The fundamental tensor g_{μν} is a 16-array `g`; its determinant g = |g_{μν}| is `g.det`.

* `delta` is δ_μ^ν of (16): 1 or 0 according as μ = ν or not.
* `minor g μ ν` is the determinant of the 3 × 3 array left when row μ and column ν of the scheme of the g_{μν} are
  struck ("die Unterdeterminante" of the entry g_{μν}).
* `gup g` is the contravariant fundamental tensor g^{μν}: the minor of each g_{μν}, with the sign (−1)^{μ+ν} of its
  place, divided by g. With the sign it is the cofactor; `Statements24.lean` says which reading (16) needs. When
  g = 0 the division gives 0 (Lean's convention).
* `dxi g dx` is dξ_σ = g_{μσ} dx_μ (p. 787).
* `up1`, `up2`, `down2`, `red`, `redUp` are the formations of p. 790: A^μ = g^{μσ} A_σ; the "Ergänzung"
  A^{μν} = g^{μα} g^{νβ} A_{αβ} of a covariant and A_{μν} = g_{μα} g_{νβ} A^{αβ} of a contravariant array; the reduced
  tensors B_{μν} = g_{μν} g^{αβ} A_{αβ} and B^{μν} = g^{μν} g_{αβ} A^{αβ}.
-/

namespace Einstein1916.Grundlage

open Matrix Finset

/-- δ_μ^ν of (16), p. 787: "wobei das Zeichen δ_μ^ν 1 oder 0 bedeutet, je nachdem μ = ν oder μ ≠ ν ist" (the print
has lost the sign between μ and ν in the second case). -/
def delta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => if μ = ν then 1 else 0

/-- p. 787, "die Unterdeterminante" of the entry g_{μν}: the determinant of the array left when row μ and column ν are
struck from the scheme of the g_{μν} ("in dem Determinantenschema der g_{μν}"). -/
def minor (g : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : ℝ := (g.submatrix μ.succAbove ν.succAbove).det

/-- p. 787, "Der kontravariante Fundamentaltensor. Bildet man in dem Determinantenschema der g_{μν} zu jedem g_{μν} die
Unterdeterminante und dividiert diese durch die Determinante g = |g_{μν}| der g_{μν}, so erhält man gewisse Größen
g^{μν} (= g^{νμ})": the minor of g_{μν} with the sign (−1)^{μ+ν} of its place, divided by g. -/
noncomputable def gup (g : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => (-1) ^ (μ.val + ν.val) * minor g μ ν / g.det

/-- p. 787: dξ_σ = g_{μσ} dx_μ. -/
def dxi (g : Matrix (Fin 4) (Fin 4) ℝ) (dx : Fin 4 → ℝ) (σ : Fin 4) : ℝ := ∑ μ, g μ σ * dx μ

/-- p. 790: A^μ = g^{μσ} A_σ. -/
noncomputable def up1 (g : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) (μ : Fin 4) : ℝ := ∑ σ, gup g μ σ * A σ

/-- p. 790: A^{μν} = g^{μα} g^{νβ} A_{αβ}, the "Ergänzung" of the covariant array A_{αβ}. -/
noncomputable def up2 (g A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ∑ α, ∑ β, gup g μ α * gup g ν β * A α β

/-- p. 790: A_{μν} = g_{μα} g_{νβ} A^{αβ}, the "Ergänzung" of the contravariant array A^{αβ}. -/
def down2 (g A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ∑ α, ∑ β, g μ α * g ν β * A α β

/-- p. 790: B_{μν} = g_{μν} g^{αβ} A_{αβ}, "den zu A_{μν} gehörigen reduzierten Tensor". -/
noncomputable def red (g A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => g μ ν * ∑ α, ∑ β, gup g α β * A α β

/-- p. 790, "Analog": B^{μν} = g^{μν} g_{αβ} A^{αβ}. -/
noncomputable def redUp (g A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => gup g μ ν * ∑ α, ∑ β, g α β * A α β

end Einstein1916.Grundlage
