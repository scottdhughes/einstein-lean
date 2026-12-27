import EinsteinFormal.Nov1915.Defs80

/-!
# Statements: coordinates with √−g constant to the second order and Σ_β ∂g^{αβ}/∂x_β = 0 at a point, leg 80g

Unprinted. On p. 786 of the paper of 4 November 1915 the coordinates of the first approximation are fixed by (22), "Wir
dürfen deshalb für die erste Näherung willkürlich festsetzen" Σ_β ∂g^{αβ}/∂x_β = 0 (leg 7, `Eq22_786`, `Eq16b_786`). Here
there is no approximation and no field equation, and the statement is about one point x at which the g_μν have the signature
of diag(−1, −1, −1, 1): for every array W of real numbers there are coordinates in which, at the point,
g_μν = diag(−1, −1, −1, 1), the first and second derivatives of det g vanish (so √−g is 1 there and constant to the second
order), Σ_β ∂g^{αβ}/∂x_β = 0 and Σ_μν g^{μν} Γ^α_μν = 0, and the first derivatives of both are the array W. There is no
condition on W; W = 0 makes both stationary at the point. Leg 80f takes coordinates in which the first derivatives of the
g_μν and the second derivatives of det g vanish at a point; in those the array of first derivatives has the trace G, the
scalar of the g_μν at the point. Here the first derivatives of the g_μν are not required to vanish. The statement is a
`Prop`, proved in `EinsteinFormal.Nov1915.Proofs80g`. New coordinates x' as in leg 80: x = φ(x'), `gpull g φ` the g'_μν, and
Γ^σ_μν = −{μν, σ} as in leg 2. (Σ_μν g^{μν} Γ^α_μν = 0 in a region is the condition of harmonic coordinates; the statement
has it at one point, with the first derivatives.)

The other nearest passages: *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), p. 689, where the γ'_μν
of the first approximation satisfy "der zusätzlichen Bedingung" (4), Σ_ν ∂γ'_μν/∂x_ν = 0 (leg 45), p. 692, where this choice
of coordinates has "keine entsprechende im allgemeinen Falle", and its Nachtrag, p. 696, which chooses the coordinates "von
vornherein so, daß √g = 1 ist" for plane waves in the first approximation (leg 47); *Über Gravitationswellen* (1918),
pp. 155–156, where (5), Σ_α ∂γ'_μα/∂x_α = 0, is "eine von uns gewählte Vorschrift, nach welcher das Koordinatensystem zu
wählen ist" (leg 39); p. 785 of 4 November 1915, where the scalar equation (21) contains Σ_αβ ∂²g^{αβ}/∂x_α∂x_β and lg √−g
(leg 3, `Eq21`). Legs 80d and 80e have √−g = 1 at a point to the second order (`CoordPoint`) and near a point with
vanishing Γ at it (`CoordGamma`); leg 80f has the scalar G in the coordinates named above (`CoordScalar`), and leg 80h
the next order there, with ∂G/∂x_c.

Not stated here: that any of the equations at the point holds in a neighbourhood of it; the relation of the two sums to (4)
of 1916 and to (5) of 1918; values other than 0 of the two sums at the point; which first derivatives of the g'_μν occur; a
signature other than that of diag(−1, −1, −1, 1).
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11

/-- Unprinted: for a metric (symmetric g_μν, det g < 0) of class C² on an open U, a point x of U at which the g_μν have the
signature of diag(−1, −1, −1, 1), and every array W_αc of real numbers, there are new coordinates x' around x: x = φ(x') on an
open V with values in U, φ one-to-one on V and of class C³ with det ∂x/∂x' ≠ 0 on V, and x = φ(y₀) with y₀ in V, in which at
y₀: g'_μν = diag(−1, −1, −1, 1); all first and all second derivatives of det g' vanish; Σ_β ∂g'^{αβ}/∂x'_β = 0 and
Σ_μν g'^{μν} Γ'^α_μν = 0 for all α; and, for all α and c, ∂/∂x'_c (Σ_β ∂g'^{αβ}/∂x'_β) = W_αc and
∂/∂x'_c (Σ_μν g'^{μν} Γ'^α_μν) = W_αc.
There is no condition on W. With W = 0, Σ_β ∂g'^{αβ}/∂x'_β and Σ_μν g'^{μν} Γ'^α_μν vanish at y₀ together with all their
first derivatives, while √−g' = 1 at y₀ and is constant there to the second order. By leg 80f, (i), in coordinates in which
moreover all first derivatives of the g'_μν vanish at y₀ the trace Σ_α W_αα is the scalar G at x; so where Σ_α W_αα ≠ G the
first derivatives of the g'_μν do not all vanish at y₀ in the coordinates of this statement
(`coordHarmonicPoint_first` in the proof file), and for W = 0 that is so wherever G ≠ 0. -/
def CoordHarmonicPoint : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) → ∀ x ∈ U,
    (∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.det ≠ 0 ∧ g x = A.transpose * Matrix.diagonal ![-1, -1, -1, 1] * A) →
    ∀ W : Fin 4 → Fin 4 → ℝ,
    ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
      gpull g φ y₀ = Matrix.diagonal ![-1, -1, -1, 1] ∧
      (∀ a, pd (fun y => (gpull g φ y).det) a y₀ = 0) ∧
      (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) ∧
      (∀ α, ∑ β, pd (fun y => (gpull g φ y)⁻¹ α β) β y₀ = 0) ∧
      (∀ α, ∑ μ, ∑ ν, (gpull g φ y₀)⁻¹ μ ν * Γ (gpull g φ) μ ν α y₀ = 0) ∧
      (∀ α c, ∑ β, pd2 (fun y => (gpull g φ y)⁻¹ α β) β c y₀ = W α c) ∧
      (∀ α c, pd (fun y => ∑ μ, ∑ ν, (gpull g φ y)⁻¹ μ ν * Γ (gpull g φ) μ ν α y) c y₀ = W α c)

end Einstein1915.Nov25
