import EinsteinFormal.Nov1915.Defs80

/-!
# Statements: the general covariance of (16b) (11 November 1915), leg 80b

*Zur allgemeinen Relativitätstheorie (Nachtrag)*, Sitzungsberichte 1915, 799–801. The statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs80b`. New coordinates x' as in leg 80, for any substitution of class C³ with
det ∂x/∂x' ≠ 0.

Not formalized here: that G_im is the only tensor available (p. 800). That coordinates with √−g = 1 can be introduced
(p. 801) is in leg 80d, for a metric of class C³ on a product of intervals.
-/

namespace Einstein1915.Nov11

open Einstein1915.Nov4

/-- p. 800: "In der früheren Mitteilung habe ich gezeigt (Gleichung (13)), daß G_im … ein kovarianter Tensor bezüglich
beliebiger Substitutionen ist", and of (16b), G_μν = −κ T_μν, "so haben wir damit allgemein kovariante Feldgleichungen
gewonnen": (16b) holds at φ(y) in the coordinates x exactly when it holds at y in the coordinates x', with T'_μν the
transformed components of T_μν. -/
def CovG800 : Prop :=
  ∀ (U V : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → Pt), IsOpen U → IsOpen V →
    (∀ y ∈ V, φ y ∈ U) → (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) → (∀ y ∈ V, (jac φ y).det ≠ 0) →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ y ∈ V,
      (∀ i m : Fin 4, ricci (gpull g φ) i m y = tlaw φ y (fun a b => ricci g a b (φ y)) i m)
      ∧ ∀ (κ : ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ),
          (∀ i m, T' i m y = tlaw φ y (fun a b => T a b (φ y)) i m) →
          ((∀ μ ν, ricci g μ ν (φ y) = -κ * T μ ν (φ y)) ↔
            ∀ μ ν, ricci (gpull g φ) μ ν y = -κ * T' μ ν y)

end Einstein1915.Nov11
