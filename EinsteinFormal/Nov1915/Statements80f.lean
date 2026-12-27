import EinsteinFormal.Nov1915.Defs80

/-!
# Statements: the scalar G in coordinates with √−g constant to the second order at a point, leg 80f

Unprinted. On p. 785 of the paper of 4 November 1915 the scalar equation (21) contains Σ_αβ ∂²g^{αβ}/∂x_α∂x_β and lg √−g
(leg 3, `Eq21`); the paper then requires (22a), "Wir aber fordern", sets Σ_β ∂g^{αβ}/∂x_β = 0 for the first approximation, the
second of its equations (22), p. 786, and remarks that (21a) does not allow √−g = 1; p. 801 of
11 November has "daß dort √−g nur dann konstant sein kann, wenn der Skalar des Energietensors verschwindet" (leg 6). Here no
field equation is supposed. The statement is about the scalar G of the g_μν at one point, in coordinates in which the first
derivatives of the g_μν and the second derivatives of det g vanish at that point (so √−g is constant there to the second
order): in all of them G is the trace of the first derivatives of Σ_β ∂g^{αβ}/∂x_β, and for the signature of
diag(−1, −1, −1, 1) every array of trace G is the array of these first derivatives in some of them, with √−g = 1 at the
point. The statement is a `Prop`, proved in `EinsteinFormal.Nov1915.Proofs80f`. New coordinates x' as in leg 80: x = φ(x'), `gpull g φ` the g'_μν.
G_im is `ricci`, its scalar G = Σ g^{im} G_im is `scal g (ricci g)`, and Γ^σ_μν = −{μν, σ} as in leg 2.

The other nearest passages: *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), p. 692, where the choice
of coordinates of the first approximation, (4), has "keine entsprechende im allgemeinen Falle", and its Nachtrag, p. 696, which
chooses the coordinates "von vornherein so, daß √g = 1 ist" for plane waves in the first approximation (leg 47). Legs 80d and
80e have √−g = 1 at a point to the second order (`CoordPoint`) and near a point with vanishing Γ at it (`CoordGamma`).

Leg 80g has coordinates in which Σ_β ∂g^{αβ}/∂x_β = 0 at the point and the first derivatives of the sum are any given array;
there the first derivatives of the g'_μν need not vanish. Leg 80h goes one order further than this leg: the third derivatives of
lg √−g and the second derivatives of Σ_μν g^{μν} Γ^α_μν, and ∂G/∂x_c.

Not stated here: that any of the equations at the point holds in a neighbourhood of it; the relation of Σ_β ∂g^{αβ}/∂x_β to
(4) of 1916; coordinates in which the first derivatives of the g'_μν do not vanish at the point; a signature other than that
of diag(−1, −1, −1, 1) in (ii).
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11

/-- Unprinted: for a metric (symmetric g_μν, det g < 0) of class C² on an open U and a point x of U.
(i) Take any new coordinates x' around x: x = φ(x') on an open V with values in U, φ of class C³ with det ∂x/∂x' ≠ 0 on V,
and x = φ(y₀) with y₀ in V. If all first derivatives of the g'_μν and all second derivatives of det g' vanish at y₀, the
scalar G at x is Σ_α ∂/∂x'_α (Σ_β ∂g'^{αβ}/∂x'_β) at y₀, and it is Σ_α ∂/∂x'_α (Σ_μν g'^{μν} Γ'^α_μν) at y₀.
(ii) If the g_μν at x have the signature of diag(−1, −1, −1, 1), then for every array W_αc of real numbers with
Σ_α W_αα = G, with G taken at x, there are such coordinates, with φ one-to-one on V, in which moreover
g'_μν = diag(−1, −1, −1, 1) at y₀ and, for all α and c, ∂/∂x'_c (Σ_β ∂g'^{αβ}/∂x'_β) = W_αc at y₀;
∂/∂x'_c (Σ_μν g'^{μν} Γ'^α_μν) has the same value at y₀. The first derivatives of det g' vanish at y₀, and so do the
Γ'^σ_μν themselves.
So for this signature the arrays of first derivatives of Σ_β ∂g'^{αβ}/∂x'_β at y₀ in coordinates of the kind in (i) are the
arrays of trace G: the sums over α in (i) are those of the diagonal c = α. W_αc = (G/4) δ_αc is one of them. Where G = 0 at
x, W = 0 gives coordinates in which all first derivatives of Σ_β ∂g'^{αβ}/∂x'_β and of Σ_μν g'^{μν} Γ'^α_μν vanish at y₀.
Where G ≠ 0, in no coordinates of the kind in (i) do all first derivatives of either vanish at y₀. -/
def CoordScalar : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) → ∀ x ∈ U,
    (∀ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V → y₀ ∈ V → φ y₀ = x → Set.MapsTo φ V U →
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) → (∀ y ∈ V, (jac φ y).det ≠ 0) →
      (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) →
      (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) →
      scal g (ricci g) x = ∑ α, ∑ β, pd2 (fun y => (gpull g φ y)⁻¹ α β) β α y₀
      ∧ scal g (ricci g) x = ∑ α, pd (fun y => ∑ μ, ∑ ν, (gpull g φ y)⁻¹ μ ν * Γ (gpull g φ) μ ν α y) α y₀)
    ∧ ((∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.det ≠ 0 ∧ g x = A.transpose * Matrix.diagonal ![-1, -1, -1, 1] * A) →
      ∀ W : Fin 4 → Fin 4 → ℝ, ∑ α, W α α = scal g (ricci g) x →
      ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
        (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
        gpull g φ y₀ = Matrix.diagonal ![-1, -1, -1, 1] ∧
        (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) ∧
        (∀ a, pd (fun y => (gpull g φ y).det) a y₀ = 0) ∧
        (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) ∧
        (∀ μ ν σ, Γ (gpull g φ) μ ν σ y₀ = 0) ∧
        (∀ α c, ∑ β, pd2 (fun y => (gpull g φ y)⁻¹ α β) β c y₀ = W α c) ∧
        (∀ α c, pd (fun y => ∑ μ, ∑ ν, (gpull g φ y)⁻¹ μ ν * Γ (gpull g φ) μ ν α y) c y₀ = W α c))

end Einstein1915.Nov25
