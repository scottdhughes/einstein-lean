import EinsteinFormal.Nov1915.Defs80

/-!
# Statements: the general covariance of (2a) and its equivalence with (6) (25 November 1915), leg 80c

*Die Feldgleichungen der Gravitation*, Sitzungsberichte 1915, 844–847: what pp. 844 and 845 say in words about the field
equations (2) and (2a). Each statement is a `Prop`, proved in `EinsteinFormal.Nov1915.Proofs80c`. New coordinates x' as in
leg 80, for any substitution of class C³ with det ∂x/∂x' ≠ 0. (2a) is `ricci g i m x = -κ * (T i m x - 1 / 2 * g x i m *
scal g T x)`, as in leg 4.

`Vac844` is a statement at one point and assumes nothing about the metric.

That coordinates with √−g = 1 can be chosen (p. 845) is in leg 80d, near any point, for a metric of class C³.
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11

/-- pp. 844–845: the field equations "beliebigen Substitutionen der Raumzeitvariabeln gegenüber kovariant" (p. 844), and
of (2a) "T ist der Skalar des Energietensors der »Materie«, die rechte Seite von (2a) ein Tensor" (p. 845). With T'_im
the transformed components of T_im: the scalar T of (5) is the same in both systems, T_im − ½ g_im T transforms as a
tensor, and (2a) holds at φ(y) in the coordinates x exactly when it holds at y in the coordinates x'. With T_im = 0 this
is the covariance of (2). -/
def Cov845 : Prop :=
  ∀ (U V : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → Pt), IsOpen U → IsOpen V →
    (∀ y ∈ V, φ y ∈ U) → (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) → (∀ y ∈ V, (jac φ y).det ≠ 0) →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (κ : ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ), ∀ y ∈ V,
      (∀ i m, T' i m y = tlaw φ y (fun a b => T a b (φ y)) i m) →
      scal (gpull g φ) T' y = scal g T (φ y)
      ∧ (∀ i m, T' i m y - 1 / 2 * gpull g φ y i m * scal (gpull g φ) T' y
          = tlaw φ y (fun a b => T a b (φ y) - 1 / 2 * g (φ y) a b * scal g T (φ y)) i m)
      ∧ ((∀ i m, ricci g i m (φ y) = -κ * (T i m (φ y) - 1 / 2 * g (φ y) i m * scal g T (φ y))) ↔
          ∀ i m, ricci (gpull g φ) i m y
            = -κ * (T' i m y - 1 / 2 * gpull g φ y i m * scal (gpull g φ) T' y))

/-- p. 844: "Die Feldgleichungen für das Vakuum, auf welche ich die Erklärung der Perihelbewegung des Merkur gegründet
habe, bleiben von dieser Modifikation unberührt." Where T_im = 0 at x, (2a) there is (2), G_im = 0, and so is
(16b) of 11 November, G_im = −κ T_im. -/
def Vac844 : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt), (∀ i m, T i m x = 0) →
    ((∀ i m, ricci g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)) ↔ ∀ i m, ricci g i m x = 0)
    ∧ ((∀ i m, ricci g i m x = -κ * T i m x) ↔ ∀ i m, ricci g i m x = 0)

/-- p. 845: "Spezialisieren wir wieder das Koordinatensystem in der gewohnten Weise, so erhalten wir an Stelle von (2a)
die äquivalenten Gleichungen" (6) with (3a). Where √−g = 1 on U (det g = −1), (2a) holds at x exactly when (6) does. -/
def Eq2a_6 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det = -1) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ x ∈ U,
      (∀ i m, ricci g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)) ↔
        ∀ i m, L16a g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)

end Einstein1915.Nov25
