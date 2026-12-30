import EinsteinFormal.Nov1915.Defs80i

/-!
# Statements: √−g constant and Σ_μν g^{μν} Γ^α_μν zero to a higher order at a point, leg 80i

Unprinted. Leg 80h has coordinates in which the first derivatives of the g_μν vanish at a point, √−g is constant there to the third order
and Σ_μν g^{μν} Γ^α_μν = 0 to the second: they exist just where G and its first derivatives vanish (`CoordThirdFlat`). This leg asks for √−g to
the order m and the sum to the order m − 1 (`Chart m`) and gives, for each m ≥ 4, a condition on polynomials that suffices for `ChartIff m`.

The polynomials. B^{μν} is a constant symmetric array of the signature named (`Sig`). A field V = (V^1, …, V^4) of polynomials in four variables
is residual (`Residual B V`) if it has no terms of degree less than 3, Σ_i ∂_i V^i = 0, and Σ_ij B^{ij} ∂_i∂_j V^k = 0 for every k. For two
fields, `pairing B V W` = Σ_ijkl B^{ij} ∂_i∂_l V^k ∂_j∂_k W^l.

`ChartStage`: if for some n ≥ 2 there is a residual V such that (a) `pairing B V V` has no terms of the degrees 2, …, n, and (b) every
polynomial agrees in the degrees 2, …, n with `pairing B V W` for some residual W, then for every metric of class C^{n+2} the coordinates of
`Chart (n + 2)` exist just where G and its first derivatives vanish (`ChartIff (n + 2)`).

`ChartStageApprox`: let n ≥ 2, let B satisfy `Sig B`, let Y be a complete real normed space and π a linear map from the polynomials to Y with
π p = 0 only for p without terms of the degrees 2, …, n, and write Q(V, W) = π(`pairing B V W`). Let V₀ be a residual field and S a linear map
from Y to the residual fields that is approximately a right inverse of W ↦ 2Q(V₀, W). Then `ChartIff (n + 2)` holds if there are real numbers
r, ε, K, R with ε, K, R ≥ 0, ‖Q(V₀, V₀)‖ ≤ r, ‖y − 2Q(V₀, S y)‖ ≤ ε‖y‖ and ‖Q(S y, S z)‖ ≤ K‖y‖‖z‖ for all y, z in Y, r + εR + KR² ≤ R and
ε + 2KR < 1.

`ChartStageFour`: the coordinates of `Chart 4`, with no hypothesis on polynomials.

In this package the hypotheses of `ChartStage` are proved for n = 2 only (that is `ChartStageFour`); by leg 80j no V meets both of them for
any n ≥ 21. Not stated here: that they can be met for any n from 3 to 20; that the conditions of `Chart m`, which concern one point, are met at
every point of a neighbourhood; other signatures.
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11 EinsteinCore.Wave

/-- Unprinted: let n ≥ 2, let B satisfy `Sig B`, and let V be a residual field of polynomials for B such that (a) `pairing B V V` has no terms of
the degrees 2, …, n and (b) for every polynomial p there is a residual W with `pairing B V W` = p in the degrees 2, …, n. Then for every
metric of class C^{n+2} on an open U and every x in U at which the g_μν have the signature of diag(−1, −1, −1, 1), the coordinates of
`Chart (n + 2)` around x exist if and only if G and all its first derivatives vanish at x. -/
def ChartStage : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → MvPolynomial (Fin 4) ℝ), 2 ≤ n → Sig B → Residual B V →
    (∀ m : Fin 4 →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → (pairing B V V).coeff m = 0) →
    (∀ p : MvPolynomial (Fin 4) ℝ, ∃ W, Residual B W ∧
      ∀ m : Fin 4 →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → (pairing B V W).coeff m = p.coeff m) →
    ChartIff (n + 2)

/-- Unprinted: let n ≥ 2 and let B satisfy `Sig B`. Let Y be a complete real normed space and π a linear map from the polynomials to Y
such that π p = 0 only if p has no terms of the degrees 2, …, n. Let V₀ be a residual field and S a linear map from Y to the residual fields,
and let r, ε, K, R be real numbers, ε, K, R ≥ 0, with ‖π(`pairing B V₀ V₀`)‖ ≤ r, ‖y − 2π(`pairing B V₀ (S y)`)‖ ≤ ε‖y‖ and
‖π(`pairing B (S y) (S z)`)‖ ≤ K‖y‖‖z‖ for all y, z in Y, r + εR + KR² ≤ R, and ε + 2KR < 1. Then the conclusion of `ChartStage` holds for n. -/
def ChartStageApprox : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin 4) (Fin 4) ℝ), 2 ≤ n → Sig B →
    ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (π : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] Y),
    (∀ p, π p = 0 → ∀ m : Fin 4 →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → p.coeff m = 0) →
    ∀ (V₀ : Fin 4 → MvPolynomial (Fin 4) ℝ) (S : Y →ₗ[ℝ] (Fin 4 → MvPolynomial (Fin 4) ℝ)) (r ε K R : ℝ),
    Residual B V₀ → (∀ y, Residual B (S y)) → 0 ≤ ε → 0 ≤ K → 0 ≤ R →
    ‖π (pairing B V₀ V₀)‖ ≤ r → (∀ y, ‖y - (2 : ℝ) • π (pairing B V₀ (S y))‖ ≤ ε * ‖y‖) →
    (∀ y z, ‖π (pairing B (S y) (S z))‖ ≤ K * ‖y‖ * ‖z‖) →
    r + ε * R + K * R ^ 2 ≤ R → ε + 2 * K * R < 1 → ChartIff (n + 2)

/-- Unprinted: for every metric of class C⁴ on an open U and every x in U at which the g_μν have the signature of diag(−1, −1, −1, 1): new
coordinates in which the first derivatives of the g_μν vanish at the point, √−g is constant there to the fourth order and
Σ_μν g^{μν} Γ^α_μν = 0 to the third order exist if and only if G and all its first derivatives vanish at x. By leg 80h the same condition
decides the orders three and two. -/
def ChartStageFour : Prop := ChartIff 4

end Einstein1915.Nov25
