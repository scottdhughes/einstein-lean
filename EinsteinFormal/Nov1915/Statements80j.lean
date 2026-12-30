import EinsteinFormal.Nov1915.Defs80j

/-!
# Statements: where √−g constant and Σ_μν g^{μν} Γ^α_μν zero to a higher order at a point ends, leg 80j

Unprinted. Leg 80i has, for each order m ≥ 4, a condition on polynomials that is sufficient for `ChartIff m`. This leg shows that `ChartIff m` is
false for every m ≥ 23: the vanishing of G and of its first derivatives at the point is then not sufficient for every metric.

`ConfJet`: the metrics g_μν = e^{2u_c} diag(−1, −1, −1, 1) of `confG`, one for each choice c of 17515 real coefficients, meet the hypotheses of
`ChartIff` and its condition on G at the origin; their g_μν are diag(−1, −1, −1, 1) there, and the first derivatives of the g_μν, G and the
first derivatives of G vanish there. `ChartRare`: for m ≥ 23 the coordinates of `Chart m` exist at the origin only for a set of coefficients c
of Lebesgue measure 0.
`ChartIffNot`: so `ChartIff m` is false for every m ≥ 23. `FieldNone`: so the two hypotheses on the residual field in `ChartStage` cannot both
be met for any n ≥ 21.

`ChartExact`: some metrics have the coordinates of `Chart m` for every m: the constant one, and one with a curvature component that is not 0.

Not stated here: that almost all metrics in a family larger than `confG` lack the coordinates; a particular c for which they do not exist; for
which m between 5 and 22 `ChartIff m` holds; that one choice of coordinates meets the conditions of `Chart m` for every m at once; that these
conditions, which concern one point, are met at every point of a neighbourhood.
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11 EinsteinCore.Wave MeasureTheory

/-- Unprinted: for every choice c of the coefficients: the g_μν of `confG c` have derivatives of every order everywhere, g_μν = g_νμ and
det g < 0 everywhere; and at the origin g_μν = diag(−1, −1, −1, 1), all first derivatives of the g_μν vanish, G = Σ_μν g^{μν} G_μν = 0 and
all first derivatives of G vanish. -/
def ConfJet : Prop :=
  ∀ c : expo → ℝ, (∀ (n : ℕ) (μ ν : Fin 4), ContDiff ℝ n fun y => confG c y μ ν) ∧ (∀ y μ ν, confG c y μ ν = confG c y ν μ) ∧
    (∀ y, (confG c y).det < 0) ∧ confG c 0 = Matrix.diagonal ![-1, -1, -1, 1] ∧ (∀ μ ν a, pd (fun y => confG c y μ ν) a 0 = 0) ∧
    scal (confG c) (ricci (confG c)) 0 = 0 ∧ ∀ a, pd (scal (confG c) (ricci (confG c))) a 0 = 0

/-- Unprinted: for every m ≥ 23, the set of the coefficients c for which the coordinates of `Chart m` exist around the origin for the metric
`confG c` has Lebesgue measure 0 in the space ℝ^17515 of all coefficients. -/
def ChartRare : Prop :=
  ∀ m : ℕ, 23 ≤ m → volume {c : expo → ℝ | Chart m Set.univ (confG c) 0} = 0

/-- Unprinted: for every m ≥ 23 it is false that, for every metric of class C^m on an open U and every x in U at which the g_μν have the
signature of diag(−1, −1, −1, 1), the coordinates of `Chart m` exist just where G and its first derivatives vanish at x. -/
def ChartIffNot : Prop := ∀ m : ℕ, 23 ≤ m → ¬ ChartIff m

/-- Unprinted: let n ≥ 21, let B satisfy `Sig B`, and let V be a residual field of polynomials for B such that `pairing B V V` has no terms of
the degrees 2, …, n. Then there is a polynomial p that agrees in the degrees 2, …, n with `pairing B V W` for no residual W. -/
def FieldNone : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → MvPolynomial (Fin 4) ℝ), 21 ≤ n → Sig B → Residual B V →
    (∀ m : Fin 4 →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → (pairing B V V).coeff m = 0) →
    ∃ p : MvPolynomial (Fin 4) ℝ, ∀ W, Residual B W →
      ∃ m : Fin 4 →₀ ℕ, 2 ≤ m.degree ∧ m.degree ≤ n ∧ (pairing B V W).coeff m ≠ p.coeff m

/-- Unprinted: for every m the coordinates of `Chart m` exist around the origin for the constant metric diag(−1, −1, −1, 1) and for the metric
`waveG`, whose curvature component (13, 31) at the origin is not 0. -/
def ChartExact : Prop :=
  (∀ m : ℕ, Chart m Set.univ (fun _ => Matrix.diagonal ![-1, -1, -1, 1]) 0) ∧ (∀ m : ℕ, Chart m Set.univ waveG 0) ∧ riem waveG 0 2 2 0 0 ≠ 0

end Einstein1915.Nov25
