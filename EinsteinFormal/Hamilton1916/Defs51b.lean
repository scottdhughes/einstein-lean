import EinsteinFormal.Hamilton1916.Defs51

/-!
# Definitions for *Hamiltonsches Prinzip und allgemeine Relativitätstheorie* (1916), leg 51 (field level)

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 1111–1116, §§ 2–3, as printed.

A field of fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ` (the g_μν, as in legs 21–55); g^{μν} at y is leg
24's `gup (g y)`, ∂g^{μν}/∂x_c leg 53's `gupd g y c μ ν`, {μν, τ} leg 25's `chr23`, √−g leg 27's `sqrtg`, B_μν of the
*Grundlage*'s (44) leg 28's `B44`. The paper's functions of the g^{μν}, g^{μν}_σ are taken at the field's jet
(`gup (g y)`, `gupd g y`); 𝔊* is `GsG κ lam` (Defs51's header), its derivatives `dFg`, `dFd`.

* `Fld k g U`: U open, the g_μν C^k on U, symmetric, with g < 0.
* `Bfd κ lam g α ν σ y` = Σ_μ ∂𝔊*/∂g^{μσ}_α g^{μν} at y: the bracket of (16), (17), (18).
* `E7 κ lam g μ ν y` = ∂/∂x_α (∂𝔊*/∂g^{μν}_α) − ∂𝔊*/∂g^{μν}: the left side of (7) at y. (7) on U with
  ∂𝔐/∂g^{μν} = m μ ν is `∀ z ∈ U, ∀ μ ν, E7 κ lam g μ ν z = m μ ν z`: only the values of ∂𝔐/∂g^{μν} along the
  solution enter (16)–(22), so 𝔐 is represented by them.
* `T19 g m ν σ y` = −Σ_μ m μ σ y g^{μν}: 𝔗^ν_σ of (19) with ∂𝔐/∂g^{μσ} = m μ σ; `Tlow g T μ ν y` = Σ_σ g_νσ T σ μ y,
  "wobei 𝔗_μν die Größen g_νσ 𝔗^σ_μ bedeuten" (p. 1116), for a mixed array `T ν σ` (upper index first).
* `t20a κ lam g ν σ y` and `t20b κ lam g ν σ y`: the first and the last expression of (20) for 𝔱^ν_σ.
* `Gsc g y` = Σ g^{μν} B_μν, the scalar of the Riemann tensor, so that 𝔊 = √−g G with G = `Gsc` ("G … gleich dem Skalar
  des Riemannschen Tensors der Krümmung", p. 1113, up to the constant factor); `Vfn g α y` = √−g (g^{αμ}{μβ, β} −
  g^{μν}{μν, α}), summed: the divergence term of footnote 2 of p. 1113 (the partial integration).
-/

namespace Einstein1916.Hamilton

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (gup sqrtg chr23 B44)
open Einstein1918.Energiesatz (GsG gupd)

/-- A field of the g_μν on U: U open, every g_μν C^k on U, symmetric, with g = |g_μν| < 0. -/
def Fld (k : WithTop ℕ∞) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) : Prop :=
  IsOpen U ∧ (∀ μ ν, ContDiffOn ℝ k (fun z => g z μ ν) U) ∧ (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) ∧
    ∀ z ∈ U, (g z).det < 0

/-- "∂𝔊*/∂g^{μσ}_α g^{μν}" of (16)–(18), at y, summed over μ. -/
noncomputable def Bfd (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α ν σ : Fin 4) (y : Pt) : ℝ :=
  ∑ μ, dFd (GsG κ lam) (gup (g y)) (gupd g y) μ σ α * gup (g y) μ ν

/-- The left side of (7), p. 1113, "∂/∂x_α (∂𝔊*/∂g^{μν}_α) − ∂𝔊*/∂g^{μν}", at y, summed over α. -/
noncomputable def E7 (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  ∑ α, pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν α) α y - dFg (GsG κ lam) (gup (g y)) (gupd g y) μ ν

/-- (19), p. 1115, "𝔗^ν_σ = −∂𝔐/∂g^{μσ} g^{μν}", with `m μ σ` for ∂𝔐/∂g^{μσ}, at y, summed over μ. -/
noncomputable def T19 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 4 → Fin 4 → Pt → ℝ) (ν σ : Fin 4) (y : Pt) : ℝ :=
  -∑ μ, m μ σ y * gup (g y) μ ν

/-- 𝔗_μν = g_νσ 𝔗^σ_μ (p. 1116) for a mixed array `T ν σ`, at y, summed over σ. -/
noncomputable def Tlow (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  ∑ σ, g y ν σ * T σ μ y

/-- The first expression of (20), p. 1115, "𝔱^ν_σ = −(∂𝔊*/∂g^{μσ}_α g^{μν}_α + ∂𝔊*/∂g^{μσ} g^{μν})", at y. -/
noncomputable def t20a (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ν σ : Fin 4) (y : Pt) : ℝ :=
  -(∑ μ, ∑ α, dFd (GsG κ lam) (gup (g y)) (gupd g y) μ σ α * gupd g y α μ ν
    + ∑ μ, dFg (GsG κ lam) (gup (g y)) (gupd g y) μ σ * gup (g y) μ ν)

/-- The last expression of (20), p. 1115, "= ½(𝔊* δ^ν_σ − ∂𝔊*/∂g^{μα}_ν g^{μα}_σ)", at y. -/
noncomputable def t20b (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ν σ : Fin 4) (y : Pt) : ℝ :=
  1 / 2 * (GsG κ lam (gup (g y)) (gupd g y) * Einstein1918.Energiesatz.dl ν σ
    - ∑ μ, ∑ α, dFd (GsG κ lam) (gup (g y)) (gupd g y) μ α ν * gupd g y σ μ α)

/-- G = Σ g^{μν} B_μν at y, B_μν of the *Grundlage*'s (44): the scalar of the Riemann tensor. -/
noncomputable def Gsc (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ := ∑ μ, ∑ ν, gup (g y) μ ν * B44 g y μ ν

/-- √−g (g^{αμ}{μβ, β} − g^{μν}{μν, α}) at y, summed over μ, β and over μ, ν. -/
noncomputable def Vfn (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α : Fin 4) (y : Pt) : ℝ :=
  sqrtg g y * (∑ μ, gup (g y) α μ * ∑ β, chr23 g μ β β y - ∑ μ, ∑ ν, gup (g y) μ ν * chr23 g μ ν α y)

end Einstein1916.Hamilton
