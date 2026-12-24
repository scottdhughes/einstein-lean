import EinsteinFormal.Grundlage1916.Defs21

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), §§ 4–5, pp. 777–781, leg 21

A. Einstein, Annalen der Physik 49 (1916), 769–822. The displays (1)–(7) and the unnumbered displays of p. 781, as
printed (pp. 777–781), and the sentences of pp. 778, 780 and 781 quoted in the docstrings.

Readings, stated once:
* The differentials are arrays `Fin 4 → ℝ` at a point. (1) is the function `mink` of the dX, (3) the sum `quad g` with
  coefficients g, (2) the matrix product `a.mulVec dx` with an arbitrary matrix α_νσ ("bestimmte lineare homogene
  Ausdrücke"); nothing ties α to the local coordinates beyond that.
* A substitution of § 5 is a map x' = φ(x) on `Pt`; (5) is read as the statement that the differential of φ at x
  (`fderiv`) applied to a displacement dx has the components Σ_ν (∂x'_σ/∂x_ν) dx_ν. In the transformation laws the
  ∂x'_σ/∂x_ν are the entries of a matrix J, the ∂x_ν/∂x'_σ those of its inverse `J⁻¹`, which the print obtains "aus der
  Umkehrung der Gleichung (5a)": the statements that use the inverse assume `J.det ≠ 0`, except `EqZeroCovariant`, which
  holds for every J (Lean's `J⁻¹` is 0 otherwise; `cov1_singular`).
* "Invariante" in (6) is read as: the sum Σ A_ν B^ν has the same value computed from the transformed components as
  from the original ones, for the one substitution J at hand.
* The laws (5a) and (7) are the functions `contra1 J` and `cov1 J` of `Defs21.lean`; "Vierervektor" is a component
  array at a point, with no field of components over a region and no composition of two substitutions.

Not formalized here: the physical claims of pp. 777–779 (local coordinates with a direct physical meaning, "ds² hat …
einen von der Orientierung des lokalen Koordinatensystems unabhängigen … Wert", the g_στ as the gravitational field,
the straight uniform motion under (4) and its curvilinear image under a substitution, which need the equation of
motion of § 9 and § 13); the Bemerkung on the summation convention (notation); the general notion of "Tensor" of p.
780 beyond the two laws of § 5 (§ 6 is leg 22). §§ 1–3, before these pages, are not formalized except for the rotating
system of pp. 774–775 (leg 81). -/

namespace Einstein1916.Grundlage

open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (eta4)

/-- p. 778, (3) from (1) and (2): "Setzt man diese Ausdrücke in (1) ein, so erhält man ds² = Σ_στ g_στ dx_σ dx_τ,
wobei die g_στ Funktionen der x_σ sein werden". For every matrix α_νσ of (2) and every dx: the value of (1) at
dX_ν = Σ_σ α_νσ dx_σ is the sum (3) with the coefficients g_στ = Σ_ν ε_ν α_νσ α_ντ, and these are symmetric in σ, τ. -/
def Eq3 : Prop := ∀ (a : Matrix (Fin 4) (Fin 4) ℝ) (dx : Fin 4 → ℝ),
  mink (a.mulVec dx) = quad (g3 a) dx ∧ ∀ σ τ, g3 a σ τ = g3 a τ σ

/-- p. 778, "Die g_στ sind hierbei so zu wählen, daß g_στ = g_τσ ist": the coefficients of a sum (3) are not
determined by its values, but can always be taken symmetric, and then they are determined: for every g the sum (3)
equals the sum with the symmetrized coefficients ½(g_στ + g_τσ), and two symmetric coefficient matrices whose
sums (3) agree for every dx are equal. -/
def Eq3Sym : Prop := ∀ g : Matrix (Fin 4) (Fin 4) ℝ,
  (∀ dx, quad g dx = quad (Matrix.of fun σ τ => (g σ τ + g τ σ) / 2) dx) ∧
  ∀ g' : Matrix (Fin 4) (Fin 4) ℝ, (∀ σ τ, g σ τ = g τ σ) → (∀ σ τ, g' σ τ = g' τ σ) →
    (∀ dx, quad g dx = quad g' dx) → g = g'

/-- p. 778, "die Summation ist über alle Werte von σ und τ zu erstrecken, so daß die Summe aus 4 × 4 Summanden
besteht, von denen 12 paarweise gleich sind": for symmetric g the summand of (σ, τ) equals that of (τ, σ), the
pairs with σ ≠ τ number 12, and the sum (3) is Σ_σ g_σσ dx_σ² + 2 Σ_{σ<τ} g_στ dx_σ dx_τ. -/
def Eq3Pairs : Prop := ∀ g : Matrix (Fin 4) (Fin 4) ℝ, (∀ σ τ, g σ τ = g τ σ) → ∀ dx : Fin 4 → ℝ,
  (∀ σ τ, g σ τ * dx σ * dx τ = g τ σ * dx τ * dx σ) ∧
  (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ p.2).card = 12 ∧
  quad g dx = ∑ σ, g σ σ * dx σ ^ 2 + 2 * ∑ σ, ∑ τ ∈ Finset.univ.filter (fun τ => σ < τ), g σ τ * dx σ * dx τ

/-- p. 778, (4): "Der Fall der gewöhnlichen Relativitätstheorie geht aus dem hier Betrachteten hervor, falls … die
g_στ die konstanten Werte (4)" annehmen: with g_στ = diag(−1, −1, −1, +1) the sum (3) is the expression (1). -/
def Eq4 : Prop := ∀ dx : Fin 4 → ℝ, quad eta4 dx = mink dx

/-- p. 780, (5): "dx'_σ = Σ_ν (∂x'_σ/∂x_ν) dx_ν". For a substitution x' = φ(x) differentiable at x, the differential
of φ at x applied to a displacement dx has the components Σ_ν (∂x'_σ/∂x_ν) dx_ν. -/
def Eq5 : Prop := ∀ (φ : Pt → Pt) (x : Pt), DifferentiableAt ℝ φ x → ∀ dx : Pt,
  fderiv ℝ φ x dx = (jac φ x).mulVec dx

/-- p. 781, "Aus (5a) folgt sogleich, daß die Summen (A^σ ± B^σ) ebenfalls Komponenten eines Vierervektors sind,
wenn A^σ und B^σ es sind": the law (5a) carries sums and differences to sums and differences, for every J. -/
def Eq5aSum : Prop := ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (A B : Fin 4 → ℝ),
  contra1 J (A + B) = contra1 J A + contra1 J B ∧ contra1 J (A - B) = contra1 J A - contra1 J B

/-- p. 781, the inversion of (5a): "durch den aus der Umkehrung der Gleichung (5a) folgenden Ausdruck
Σ_σ (∂x_ν/∂x'_σ) B^{σ'}". When J is invertible, B^ν = Σ_σ (∂x_ν/∂x'_σ) B^{σ'} with B^{σ'} by (5a). -/
def Eq5aInv : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → ∀ (B : Fin 4 → ℝ) (ν : Fin 4),
  B ν = ∑ σ, J⁻¹ ν σ * contra1 J B σ

/-- p. 781, (6) ⟹ (7): "Vier Größen A_ν nennen wir die Komponenten eines kovarianten Vierervektors, wenn für jede
beliebige Wahl des kontravarianten Vierervektors B^ν Σ_ν A_ν B^ν = Invariante. … Hieraus folgt aber, weil in dieser
Gleichung die B^{σ'} unabhängig voneinander frei wählbar sind, das Transformationsgesetz A'_σ = Σ_ν (∂x_ν/∂x'_σ) A_ν".
When J is invertible: if Σ_σ A'_σ B^{σ'} = Σ_ν A_ν B^ν for every B, B^{σ'} being (5a) of B, then A' is (7) of A. -/
def Eq6To7 : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → ∀ A A' : Fin 4 → ℝ,
  (∀ B : Fin 4 → ℝ, ∑ σ, A' σ * contra1 J B σ = ∑ ν, A ν * B ν) → A' = cov1 J A

/-- p. 781, the converse the definition (6) needs: the law (7) makes Σ A_ν B^ν invariant. When J is invertible,
Σ_σ A'_σ B^{σ'} = Σ_ν A_ν B^ν for every B, with A' by (7) and B^{σ'} by (5a). -/
def Eq7To6 : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → ∀ A B : Fin 4 → ℝ,
  ∑ σ, cov1 J A σ * contra1 J B σ = ∑ ν, A ν * B ν

/-- p. 780, "Die nachher als Tensoren bezeichneten Dinge sind ferner dadurch gekennzeichnet, daß die
Transformationsgleichungen für ihre Komponenten linear und homogen sind. Demnach verschwinden sämtliche Komponenten
im neuen System, wenn sie im ursprünglichen System sämtlich verschwinden": the laws (5a) and (7) carry a multiple
c·A to c times the image, and the zero array to the zero array, for every J. -/
def EqZeroCovariant : Prop := ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (A : Fin 4 → ℝ),
  contra1 J (c • A) = c • contra1 J A ∧ cov1 J (c • A) = c • cov1 J A ∧
  contra1 J 0 = 0 ∧ cov1 J 0 = 0

end Einstein1916.Grundlage
