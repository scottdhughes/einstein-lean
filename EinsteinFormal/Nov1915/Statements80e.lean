import EinsteinFormal.Nov1915.Defs80

/-!
# Statements: √−g = 1 near a point with vanishing Γ at the point, leg 80e

An addition, not a statement of the papers. The papers of 4 and 25 November 1915 state the energy law with the components t^λ_σ of the gravitational
field, (20a) of 4 November and (8a) of 25 November, which contain the Γ^σ_μν quadratically. Here: the choice √−g = 1 near a
point leaves the freedom to make every Γ^σ_μν, and with them every t^λ_σ, vanish at that point. The statement is a `Prop`,
proved in `EinsteinFormal.Nov1915.Proofs80e`. New coordinates x' as in leg 80: x = φ(x'). (2a) is written as in leg 80c;
t^λ_σ is `t20a` (leg 3), which is the t^λ_σ of (8a) (leg 5, `Eq8a`).

Not stated here: anything about the t^λ_σ at other points, or about their integrals.
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11

/-- An addition: for a metric (symmetric g_μν, det g < 0) of class C³ on an open U, every point x of U has coordinates x', depending on x, with
det g' = −1 (√−g' = 1) on a whole neighbourhood V of y₀ = x'(x) and all first derivatives of the g'_μν zero at y₀. There
every Γ'^σ_μν vanishes, every t'^λ_σ vanishes for every κ, and, for every κ and T_im with T'_im the transformed components,
(2a) holds at x in the given coordinates exactly when Σ_α ∂Γ'^α_im/∂x'_α = −κ(T'_im − ½ g'_im T') holds at y₀. -/
def CoordGamma : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) → ∀ x ∈ U,
    ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
      (∀ μ ν, ContDiffOn ℝ 2 (fun y => gpull g φ y μ ν) V) ∧ (∀ y ∈ V, (gpull g φ y).det = -1) ∧
      (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) ∧ (∀ μ ν σ, Γ (gpull g φ) μ ν σ y₀ = 0) ∧
      (∀ (κ : ℝ) (l σ : Fin 4), t20a (gpull g φ) κ l σ y₀ = 0) ∧
      ∀ (κ : ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ),
        (∀ i m, T' i m y₀ = tlaw φ y₀ (fun a b => T a b x) i m) →
        ((∀ i m, ricci g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)) ↔
          ∀ i m, ∑ α, pd (Γ (gpull g φ) i m α) α y₀
            = -κ * (T' i m y₀ - 1 / 2 * gpull g φ y₀ i m * scal (gpull g φ) T' y₀))

end Einstein1915.Nov25
