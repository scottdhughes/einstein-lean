import EinsteinFormal.Nov1915.Defs80h

/-!
# Statements: √−g to the third order and Σ_μν g^{μν} Γ^α_μν to the second order at a point, leg 80h

Unprinted. Leg 80f takes coordinates in which the first derivatives of the g_μν and the second derivatives of det g vanish at a
point, and has the first derivatives of Σ_μν g^{μν} Γ^α_μν there. This leg goes one order further. In all coordinates (of class C⁴) in
which the first derivatives of the g_μν vanish at the point,

  Σ_α ∂²/∂x_α∂x_c (Σ_μν g^{μν} Γ^α_μν) + Σ_μν g^{μν} ∂³ lg √−g/∂x_μ∂x_ν∂x_c = ∂G/∂x_c

there (`CoordThird`, (i); the second derivatives of lg √−g need not vanish). If g_μν = diag(−1, −1, −1, 1) and the first derivatives
vanish at the point, a change of coordinates with ∂x_μ/∂x'_ν = δ_μν there that leaves the first and second derivatives of the g_μν at
the point as they are can give the two arrays of derivatives any values that have the symmetry of such derivatives and satisfy this
equation, and no others (`CoordThird`, (ii)). For the signature of diag(−1, −1, −1, 1), coordinates in which the first derivatives of the
g_μν vanish at the point, √−g is constant there to the third order and Σ_μν g^{μν} Γ^α_μν = 0 to the second order exist just where G and its
first derivatives vanish (`CoordThirdFlat`). Each statement is a `Prop`, proved in `EinsteinFormal.Nov1915.Proofs80h`. New coordinates x' as in leg 80: x = φ(x'), `gpull g φ` the g'_μν. G is
`scal g (ricci g)`, and Γ^σ_μν = −{μν, σ} as in leg 2. No field equation is supposed.

The proof file also has the substitution of the fourth degree. If a cubic form f and quadratic forms H_a satisfy
Σ_i ε_i ∂²f/∂x_i² = Σ_a ∂H_a/∂x_a, there are homogeneous forms q_a of the fourth degree with Σ_a ∂q_a/∂x_a = f and Σ_i ε_i ∂²q_a/∂x_i² = H_a
(`quartic_forms`); for the coefficients, `solve_quartic` of `Alg80h` has that this condition is also necessary. And it has an example
(`coordThird_flrw`): for ds² = −(1 + t³)(dx₁² + dx₂² + dx₃²) + dt², at the origin, G = 0 and ∂G/∂t = 18, so that the coordinates of leg 80f with W = 0 exist there and
those of `CoordThirdFlat` do not.

The nearest passages: p. 785 of 4 November 1915, where the scalar equation (21) contains Σ_αβ ∂²g^{αβ}/∂x_α∂x_β and lg √−g
(leg 3, `Eq21`), and p. 786, where the coordinates of the first approximation are fixed by (22); p. 801 of 11 November, "daß dort
√−g nur dann konstant sein kann, wenn der Skalar des Energietensors verschwindet" (leg 6); *Näherungsweise Integration der
Feldgleichungen der Gravitation* (1916), p. 692, where the choice of coordinates of the first approximation, (4), has "keine
entsprechende im allgemeinen Falle". None of them has third derivatives of the g_μν.

Not stated here: anything about coordinates in which the first derivatives of the g'_μν do not vanish at the point (leg 80g has
such coordinates, in which the condition of leg 80f on the trace of the first derivatives of Σ_β ∂g^{αβ}/∂x_β is absent); that any of the equations at the point holds in a neighbourhood
of it; orders higher than those named; a signature other than that of diag(−1, −1, −1, 1) in `CoordThird` (ii) and `CoordThirdFlat`.
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11

/-- Unprinted: for a metric (symmetric g_μν, det g < 0) of class C³ on an open U and a point x of U.
(i) Take any new coordinates x' around x: x = φ(x') on an open V with values in U, φ of class C⁴ with det ∂x/∂x' ≠ 0 on V, and
x = φ(y₀) with y₀ in V. If all first derivatives of the g'_μν vanish at y₀, then at y₀
G = Σ_α ∂/∂x'_α (Σ_μν g'^{μν} Γ'^α_μν) + Σ_μν g'^{μν} ∂² lg √−g'/∂x'_μ∂x'_ν and, for every c,
∂G/∂x'_c = Σ_α ∂²/∂x'_α∂x'_c (Σ_μν g'^{μν} Γ'^α_μν) + Σ_μν g'^{μν} ∂³ lg √−g'/∂x'_μ∂x'_ν∂x'_c.
(ii) Let g_μν = diag(−1, −1, −1, 1) and let all first derivatives of the g_μν vanish at x. Then for real numbers a_μνc and K_αcd the
following are equivalent. First: there are such coordinates, with φ one-to-one on V, ∂x_μ/∂x'_ν = δ_μν at y₀, the first and second
derivatives of the g'_μν at y₀ equal to those of the g_μν at x, and ∂³ lg √−g'/∂x'_μ∂x'_ν∂x'_c = a_μνc and
∂²/∂x'_c∂x'_d (Σ_μν g'^{μν} Γ'^α_μν) = K_αcd at y₀. Second: a_μνc is symmetric in its three indices, K_αcd is symmetric in c and d, and
Σ_α K_ααc + Σ_μ ε_μ a_μμc = ∂G/∂x_c at x for every c, with ε = (−1, −1, −1, 1). -/
def CoordThird : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) → ∀ x ∈ U,
    (∀ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V → y₀ ∈ V → φ y₀ = x → Set.MapsTo φ V U →
      (∀ a, ContDiffOn ℝ 4 (fun z => φ z a) V) → (∀ y ∈ V, (jac φ y).det ≠ 0) →
      (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) →
      scal g (ricci g) x = ∑ α, pd (conG (gpull g φ) α) α y₀
        + ∑ μ, ∑ ν, (gpull g φ y₀)⁻¹ μ ν * pd2 (lgdet (gpull g φ)) μ ν y₀
      ∧ ∀ c, pd (fun y => scal g (ricci g) (φ y)) c y₀ = ∑ α, pd2 (conG (gpull g φ) α) α c y₀
        + ∑ μ, ∑ ν, (gpull g φ y₀)⁻¹ μ ν * pd3 (lgdet (gpull g φ)) μ ν c y₀)
    ∧ (g x = Matrix.diagonal ![-1, -1, -1, 1] → (∀ μ ν c, pd (fun y => g y μ ν) c x = 0) →
      ∀ a K : Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
        (∀ a, ContDiffOn ℝ 4 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧ jac φ y₀ = 1 ∧
        (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) ∧
        (∀ μ ν c d, pd2 (fun y => gpull g φ y μ ν) c d y₀ = pd2 (fun y => g y μ ν) c d x) ∧
        (∀ μ ν c, pd3 (lgdet (gpull g φ)) μ ν c y₀ = a μ ν c) ∧
        (∀ α c d, pd2 (conG (gpull g φ) α) c d y₀ = K α c d))
      ↔ (∀ μ ν c, a μ ν c = a ν μ c ∧ a μ ν c = a μ c ν) ∧ (∀ α c d, K α c d = K α d c) ∧
        ∀ c, ∑ α, K α α c + ∑ μ, (![-1, -1, -1, 1] : Fin 4 → ℝ) μ * a μ μ c = pd (scal g (ricci g)) c x)

/-- Unprinted: for a metric (symmetric g_μν, det g < 0) of class C³ on an open U and a point x of U at which the g_μν have the
signature of diag(−1, −1, −1, 1), the following are equivalent. First: there are new coordinates x' around x (x = φ(x') on an open V
with values in U, φ one-to-one on V and of class C⁴ with det ∂x/∂x' ≠ 0 on V, x = φ(y₀) with y₀ in V) in which at y₀:
g'_μν = diag(−1, −1, −1, 1); all first derivatives of the g'_μν vanish; all first, second and third derivatives of det g' vanish; and
Σ_μν g'^{μν} Γ'^α_μν vanishes with all its first and second derivatives. Second: G and all its first derivatives vanish at x.
By leg 80f, G = 0 alone is the condition for the second derivatives of det g' and the first derivatives of the sum. -/
def CoordThirdFlat : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) → ∀ x ∈ U,
    (∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.det ≠ 0 ∧ g x = A.transpose * Matrix.diagonal ![-1, -1, -1, 1] * A) →
    ((∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
        (∀ a, ContDiffOn ℝ 4 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
        gpull g φ y₀ = Matrix.diagonal ![-1, -1, -1, 1] ∧
        (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) ∧
        (∀ a, pd (fun y => (gpull g φ y).det) a y₀ = 0) ∧
        (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) ∧
        (∀ a b c, pd3 (fun y => (gpull g φ y).det) a b c y₀ = 0) ∧
        (∀ α, conG (gpull g φ) α y₀ = 0) ∧
        (∀ α c, pd (conG (gpull g φ) α) c y₀ = 0) ∧
        (∀ α c d, pd2 (conG (gpull g φ) α) c d y₀ = 0))
      ↔ scal g (ricci g) x = 0 ∧ ∀ c, pd (scal g (ricci g)) c x = 0)

end Einstein1915.Nov25
