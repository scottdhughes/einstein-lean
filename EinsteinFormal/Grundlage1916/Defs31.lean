import EinsteinFormal.Grundlage1916.Defs30
import EinsteinFormal.Nov1915.Defs3

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 15

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 15 "Hamiltonsche Funktion für das Gravitationsfeld,
Impulsenergiesatz", pp. 804–806, the displays as printed.

The layer is that of legs 21–30. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a field of
fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; g^{μν} is leg 24's `gup` (`gup g μ ν` = (g⁻¹)_{νμ});
Γ^τ_{μν}
of (45) is leg 29's `Gam45 g μ ν τ y` (the upper index last); the left side of the first row of (47) is leg 30's
`row47`; √−g is leg 27's `sqrtg`; the field of fundamental tensors that the constant values (4) give in a system whose
points have K₀ coordinates φ(x′) is leg 29's `flatPull φ`.

"H als Funktion der g^{μν} und der g^{μν}_σ" is the jet of the 4 November 1915 paper (leg 3,
`EinsteinFormal.Nov1915.Defs3`): a matrix `G` for g^{μν} and an array `D` with `D σ μ ν` for g^{μν}_σ, independent
variables; there H is `LagJ G D`, Γ^σ_{μν} is `ΓJ G D μ ν σ` and ∂g_{mn}/∂x_c is `dlow G D c m n` (from the g^{μν}_c by
(31)).

* `H47a g y` is H of (47a), g^{μν} Γ^α_{μβ} Γ^β_{να} summed over μ, ν, α, β, at y.
* `gdu g σ y μ ν` is g^{μν}_σ = ∂g^{μν}/∂x_σ at y (p. 804).
* `t49 g κ α σ y` is t^α_σ of (49) at y, from −2κ t^α_σ = g^{μν}_σ ∂H/∂g^{μν}_α − δ^α_σ H with ∂H/∂g^{μν}_α = Γ^α_{μν}
  of (48).
* `rhs50 g α σ y` is the right side of (50) with λ for the index summed in its first term (the CPAE translation's
  letter); `h50 g α y` is that first term's sum with the print's α held fixed, a diagnostic reading (under the
  convention of p. 781 the printed term, with α both free and repeated, is no well-formed sum), and `lit50 g α σ y` the
  right side of (50) read so.
* `div51 g σ μ y` is ∂(g^{σβ} Γ^α_{μβ})/∂x_α summed over α and β, the first term of the third mixed row of p. 806 and
  the left side of (51).
* `rhs804 G D μ α β` is −½ g^{μν} g^{βλ}(∂g_{νλ}/∂x_α + ∂g_{αλ}/∂x_ν − ∂g_{αν}/∂x_λ) at the jet, summed over ν and λ,
  the bracket of the last display of p. 804 with the index of the middle term below; `rhs804p` the same with the
  print's ∂g^{αλ}/∂x_ν; `XJ G D α μ β` the part of the bracket's sum from its last two terms,
  g^{μν} g^{βλ}(∂g_{αλ}/∂x_ν − ∂g_{αν}/∂x_λ).
* `sqz` is the substitution x ↦ (e^{x₄} x₁, e^{−x₄} x₂, x₃, x₄) (Einstein's indices), with Jacobian determinant 1; the
  field `flatPull sqz` is the constant field (4) seen in the system whose points x′ have K₀ coordinates sqz(x′).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd dlow ΓJ)

/-- H of (47a), p. 804, "H = g^{μν} Γ^α_{μβ} Γ^β_{να}", at y, summed over μ, ν, α and β. -/
noncomputable def H47a (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ :=
  ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g y) μ ν * Gam45 g μ β α y * Gam45 g ν α β y

/-- g^{μν}_σ of p. 804, "g^{μν}_σ (= ∂g^{μν}/∂x_σ)", at y. -/
noncomputable def gdu (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ : Fin 4) (y : Pt) (μ ν : Fin 4) : ℝ :=
  pd (fun z => gup (g z) μ ν) σ y

/-- t^α_σ of (49), p. 805, "−2κ t^α_σ = g^{μν}_σ ∂H/∂g^{μν}_α − δ^α_σ H", with Γ^α_{μν} for ∂H/∂g^{μν}_α by (48), at y,
summed over μ and ν. -/
noncomputable def t49 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (α σ : Fin 4) (y : Pt) : ℝ :=
  -(1 / (2 * κ)) * (∑ μ, ∑ ν, gdu g σ y μ ν * Gam45 g μ ν α y - (if α = σ then 1 else 0) * H47a g y)

/-- The right side of (50), p. 806, ½ δ^α_σ g^{μν} Γ^λ_{μβ} Γ^β_{νλ} − g^{μν} Γ^α_{μβ} Γ^β_{νσ}, with λ (summed) for
the print's second α in the first term: ½ δ^α_σ H − Σ_{μνβ} g^{μν} Γ^α_{μβ} Γ^β_{νσ} at y. -/
noncomputable def rhs50 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α σ : Fin 4) (y : Pt) : ℝ :=
  1 / 2 * (if α = σ then 1 else 0) * H47a g y
    - ∑ μ, ∑ ν, ∑ β, gup (g y) μ ν * Gam45 g μ β α y * Gam45 g ν σ β y

/-- The sum in the first term of (50) as printed, g^{μν} Γ^α_{μβ} Γ^β_{να} with α the free index of δ^α_σ, summed over
μ, ν and β only, at y. -/
noncomputable def h50 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α : Fin 4) (y : Pt) : ℝ :=
  ∑ μ, ∑ ν, ∑ β, gup (g y) μ ν * Gam45 g μ β α y * Gam45 g ν α β y

/-- The right side of (50) read with the print's α held fixed (a diagnostic reading): ½ δ^α_σ (`h50 g α y`) − Σ_{μνβ}
g^{μν} Γ^α_{μβ} Γ^β_{νσ} at y. -/
noncomputable def lit50 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α σ : Fin 4) (y : Pt) : ℝ :=
  1 / 2 * (if α = σ then 1 else 0) * h50 g α y
    - ∑ μ, ∑ ν, ∑ β, gup (g y) μ ν * Gam45 g μ β α y * Gam45 g ν σ β y

/-- "∂/∂x_α (g^{σβ} Γ^α_{μβ})" of p. 806 and of (51), at y, summed over α and β. -/
noncomputable def div51 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ μ : Fin 4) (y : Pt) : ℝ :=
  ∑ α, ∑ β, pd (fun z => gup (g z) σ β * Gam45 g μ β α z) α y

/-- The bracket of the last display of p. 804 at the jet, with ∂g_{αλ}/∂x_ν in the middle:
−½ Σ_{νλ} g^{μν} g^{βλ}(∂g_{νλ}/∂x_α + ∂g_{αλ}/∂x_ν − ∂g_{αν}/∂x_λ). -/
noncomputable def rhs804 (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ α β : Fin 4) : ℝ :=
  -(1 / 2) * ∑ ν, ∑ l, G μ ν * G β l * (dlow G D α ν l + dlow G D ν α l - dlow G D l α ν)

/-- The same bracket as printed, with ∂g^{αλ}/∂x_ν (the jet's `D ν α l`) in the middle. -/
noncomputable def rhs804p (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ α β : Fin 4) : ℝ :=
  -(1 / 2) * ∑ ν, ∑ l, G μ ν * G β l * (dlow G D α ν l + D ν α l - dlow G D l α ν)

/-- The sum from "den beiden letzten Termen der runden Klammer" (p. 805): Σ_{νλ} g^{μν} g^{βλ}(∂g_{αλ}/∂x_ν −
∂g_{αν}/∂x_λ) at the jet. -/
noncomputable def XJ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (α μ β : Fin 4) : ℝ :=
  ∑ ν, ∑ l, G μ ν * G β l * (dlow G D ν α l - dlow G D l α ν)

/-- The substitution x ↦ (e^{x₄} x₁, e^{−x₄} x₂, x₃, x₄) (Einstein's indices; Lean's x₃ for x₄), with inverse
x ↦ (e^{−x₄} x₁, e^{x₄} x₂, x₃, x₄). -/
noncomputable def sqz : Pt ≃ Pt where
  toFun x := ![Real.exp (x 3) * x 0, Real.exp (-x 3) * x 1, x 2, x 3]
  invFun x := ![Real.exp (-x 3) * x 0, Real.exp (x 3) * x 1, x 2, x 3]
  left_inv x := by
    funext i
    fin_cases i <;> simp [← mul_assoc, ← Real.exp_add]
  right_inv x := by
    funext i
    fin_cases i <;> simp [← mul_assoc, ← Real.exp_add]

end Einstein1916.Grundlage
