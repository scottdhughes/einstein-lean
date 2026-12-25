import EinsteinFormal.Nov1915.Defs80

/-!
# Statements: coordinates with √−g = 1 (11 and 25 November 1915), leg 80d

*Zur allgemeinen Relativitätstheorie (Nachtrag)*, Sitzungsberichte 1915, p. 801, and *Die Feldgleichungen der Gravitation*,
p. 845: coordinates in which √−g = 1 can be introduced, and there (2a) becomes (6). Each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs80d`. New coordinates x' as in leg 80: x = φ(x'), `gpull g φ` the g'_μν; √−g = 1 is
det g = −1. (2a) and (6) are written as in leg 80c. A metric is here a symmetric field of real g_μν with det g < 0 on the
region, and its class is that of its components there.

`Coord801` and `Coord845` take a metric of class C³; the new coordinates are then of class C³ and the g'_μν of class C², as
`Eq2a_6` (leg 80c) and `Eq16b_16` (leg 6) require; class C³ of the g'_μν, which some statements of legs 4–6 require, is not
asserted. `Coord801` covers a
whole region when it is a product of four open intervals, bounded or not; `Coord845` covers a neighbourhood of any point
of any open region. `Eq2a_6_jet` and `CoordPoint` are additions, not statements of the two papers: they take a metric of class C² and concern one point.

Not formalized here: a general statement on coordinates with √−g = 1 on the whole of a region of another shape, or on a
neighbourhood for every metric of class C².
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11

/-- p. 801: "Es ist nämlich klar, daß wir ein neues Koordinatensystem einführen können, derart, daß mit Bezug auf dieses
überall √−g = 1 ist", for a metric of class C³ given on a product of open intervals (each `I i` open and order-connected; ℝ is
allowed, so all of ℝ⁴ is). There is an open V and a one-to-one φ from V onto the whole region, of class C³ with
det ∂x/∂x' ≠ 0, such that the g'_μν are of class C² and det g' = −1 everywhere on V. -/
def Coord801 : Prop :=
  ∀ (I : Fin 4 → Set ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), (∀ i, IsOpen (I i)) → (∀ i, (I i).OrdConnected) →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) (Set.univ.pi I)) →
    (∀ y ∈ Set.univ.pi I, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ Set.univ.pi I, (g y).det < 0) →
    ∃ (V : Set Pt) (φ : Pt → Pt), IsOpen V ∧ Set.BijOn φ V (Set.univ.pi I) ∧
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
      (∀ μ ν, ContDiffOn ℝ 2 (fun y => gpull g φ y μ ν) V) ∧ ∀ y ∈ V, (gpull g φ y).det = -1

/-- p. 845: "Spezialisieren wir wieder das Koordinatensystem in der gewohnten Weise, so erhalten wir an Stelle von (2a)
die äquivalenten Gleichungen" (6) with (3a), √−g = 1. For a metric of class C³ on an open U there are such coordinates near every point x of U: φ is
one-to-one and of class C³ on an open V, with values in U, det ∂x/∂x' ≠ 0 and φ(y₀) = x; det g' = −1 on V; and for every κ
and T_im, with T'_im the transformed components at y, (2a) holds at φ(y) in the coordinates x exactly when (6) holds at y in
the coordinates x', for every y in V. -/
def Coord845 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) → ∀ x ∈ U,
    ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
      (∀ μ ν, ContDiffOn ℝ 2 (fun y => gpull g φ y μ ν) V) ∧ (∀ y ∈ V, (gpull g φ y).det = -1) ∧
      ∀ (κ : ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ), ∀ y ∈ V,
        (∀ i m, T' i m y = tlaw φ y (fun a b => T a b (φ y)) i m) →
        ((∀ i m, ricci g i m (φ y) = -κ * (T i m (φ y) - 1 / 2 * g (φ y) i m * scal g T (φ y))) ↔
          ∀ i m, L16a (gpull g φ) i m y
            = -κ * (T' i m y - 1 / 2 * gpull g φ y i m * scal (gpull g φ) T' y))

/-- An addition: for a metric of class C² on an open U and a point x of U, it suffices for `Eq2a_6` and for the vanishing of
S_im that the first and second derivatives of det g vanish at x; the value of det g there may be any negative number. Then
S_im of (13b) vanishes at x, G_im is there the left side of (6), and for every κ and T_im (2a) holds at x exactly when (6)
does. -/
def Eq2a_6_jet : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) → ∀ x ∈ U,
    (∀ a, pd (fun y => (g y).det) a x = 0) → (∀ a b, pd2 (fun y => (g y).det) a b x = 0) →
    (∀ i m, S13b g i m x = 0) ∧ (∀ i m, ricci g i m x = L16a g i m x) ∧
      ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
        (∀ i m, ricci g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)) ↔
          ∀ i m, L16a g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)

/-- An addition: for a metric of class C², every point x of an open U has coordinates, of class C^∞ and depending on x, in
which √−g = 1 holds at x to the second order: det g' = −1 at y₀ = x'(x), and the first and second derivatives of det g'
vanish there. For every κ and T_im, with T'_im the transformed components at y₀, (2a) holds at x in the given coordinates exactly when (6) holds at y₀ in the new ones.
Nothing is said about (6) at other points of V. -/
def CoordPoint : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) → ∀ x ∈ U,
    ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
      (gpull g φ y₀).det = -1 ∧ (∀ a, pd (fun y => (gpull g φ y).det) a y₀ = 0) ∧
      (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) ∧
      ∀ (κ : ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ),
        (∀ i m, T' i m y₀ = tlaw φ y₀ (fun a b => T a b x) i m) →
        ((∀ i m, ricci g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)) ↔
          ∀ i m, L16a (gpull g φ) i m y₀
            = -κ * (T' i m y₀ - 1 / 2 * gpull g φ y₀ i m * scal (gpull g φ) T' y₀))

end Einstein1915.Nov25
