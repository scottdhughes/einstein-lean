import EinsteinFormal.Grundlage1916.Defs31
import EinsteinFormal.Nov1915.Defs4

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 16

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 16 "Allgemeine Fassung der Feldgleichungen der Gravitation", pp.
807–808, the displays as printed: p. 807 (Δφ = 0, Δφ = 4πκϱ, (52), footnote 1)) and p. 808 ((53); the rows after it are
§ 17's).

The layer is that of legs 21–31. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a field of
fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; g^{μν} is leg 24's `gup` (`gup g μ ν` = (g⁻¹)_{νμ});
Γ^τ_{μν}
is leg 29's `Gam45 g μ ν τ y`; the left side of the first row of (47) is leg 30's `row47`, the left side of (51) leg
31's `div51`, and t^α_σ of (49) leg 31's `t49 g κ α σ y` (the upper index first).

The energy tensor of matter T^α_σ is an array of functions `T : Fin 4 → Fin 4 → Pt → ℝ`, `T α σ y` = T^α_σ at y (the
upper index first, as `t49`).

* `Tlow g T σ τ y` is T_{στ} of footnote 1) of p. 807, Σ_α g_{ατ} T^α_σ at y (the print has g_{στ}, see the header of
  `Statements32`).
* `Tup g T α β y` is T^{αβ} of the same footnote, Σ_σ g^{σβ} T^α_σ at y.
* `laue T y` is T = T^μ_μ of p. 807, "Lauescher Skalar", at y.
* `rhs52 g κ T σ μ y` is the right side of the first row of (52), −κ[(t^σ_μ + T^σ_μ) − ½ δ^σ_μ (t + T)] with t = t^α_α,
  at y: the right side of (51) with t^σ_μ + T^σ_μ for t^σ_μ.
* `rhs53 g κ T μ ν y` is the right side of the first row of (53), −κ(T_{μν} − ½ g_{μν} T), at y.
* For a constant λ, `rhs53lam g κ lam T μ ν y` is −κ(T_{μν} − λ g_{μν} T) and `rhs52lam g κ lam T σ μ y` is
  −κ[(t^σ_μ + T^σ_μ) − ½ δ^σ_μ t − λ δ^σ_μ T]; at λ = ½ they are `rhs53` and `rhs52`.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt)

/-- T_{στ} of footnote 1) of p. 807, "g_{στ} T_σ^α = T_{στ}", with g_{ατ} for the print's g_{στ}: Σ_α g_{ατ} T^α_σ at
y. -/
noncomputable def Tlow (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ τ : Fin 4) (y : Pt) : ℝ :=
  ∑ α, g y α τ * T α σ y

/-- T^{αβ} of footnote 1) of p. 807, "g^{σβ} T_σ^α = T^{αβ}": Σ_σ g^{σβ} T^α_σ at y. -/
noncomputable def Tup (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (α β : Fin 4) (y : Pt) : ℝ :=
  ∑ σ, gup (g y) σ β * T α σ y

/-- T of p. 807, "wobei T = T_μ^μ gesetzt ist (Lauescher Skalar)": Σ_μ T^μ_μ at y. -/
noncomputable def laue (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) : ℝ :=
  ∑ μ, T μ μ y

/-- The right side of the first row of (52), p. 807, "−κ[(t_μ^σ + T_μ^σ) − ½ δ_μ^σ (t + T)]", with t = t^α_α
(leg 31's `t49`) and T = `laue T`, at y. -/
noncomputable def rhs52 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ μ : Fin 4)
    (y : Pt) : ℝ :=
  -κ * ((t49 g κ σ μ y + T σ μ y) - 1 / 2 * (if σ = μ then 1 else 0) * (∑ α, t49 g κ α α y + laue T y))

/-- The right side of the first row of (53), p. 808, "−κ(T_{μν} − ½ g_{μν} T)", at y. -/
noncomputable def rhs53 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4)
    (y : Pt) : ℝ :=
  -κ * (Tlow g T μ ν y - 1 / 2 * g y μ ν * laue T y)

/-- −κ(T_{μν} − λ g_{μν} T) at y, for a constant λ: the right side of (53) with λ for ½. -/
noncomputable def rhs53lam (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ lam : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (μ ν : Fin 4) (y : Pt) : ℝ :=
  -κ * (Tlow g T μ ν y - lam * g y μ ν * laue T y)

/-- −κ[(t^σ_μ + T^σ_μ) − ½ δ^σ_μ t − λ δ^σ_μ T] at y, for a constant λ: the right side of the mixed form of the equation
with `rhs53lam` (raising the index of `rhs53lam` alone gives −κ(T^σ_μ − λ δ^σ_μ T), without the −κ(t^σ_μ − ½ δ^σ_μ t)
that comes from the left side). -/
noncomputable def rhs52lam (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ lam : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (σ μ : Fin 4) (y : Pt) : ℝ :=
  -κ * ((t49 g κ σ μ y + T σ μ y) - 1 / 2 * (if σ = μ then 1 else 0) * ∑ α, t49 g κ α α y
    - lam * (if σ = μ then 1 else 0) * laue T y)

end Einstein1916.Grundlage
