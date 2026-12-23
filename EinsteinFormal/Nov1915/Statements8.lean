import EinsteinFormal.Nov1915.Defs8

/-!
# Statements: *Erklärung der Perihelbewegung des Merkur* (18 November 1915), §§ 1–2

Same layout as `EinsteinFormal.Nov1915.Statements7`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs8`. Pages: pp. 833–837.

**"Größen erster Ordnung."** The deviations of the g_μν from (4) are of first order; in (4b) they are the multiples of
α. A claim that an expression F vanishes "in Größen erster Ordnung" at a point x is read as F = 0 at α = 0 and
`HasDerivAt (fun α => F α x) 0 0`; "bei Vernachlässigung von Größen dritter und höherer Ordnung" as an `IsLittleO`
against α². Unlike leg 7, the small parameter is the α of one explicit field, not an arbitrary ray of jets.

**Misprints**, each stated here in its corrected form: (4a) δ_ρσ for −δ_ρσ (condition 4 uses (4)); (6a) x_τ/r² for
x_τ/r³; p. 835, Σ_σ Γ^σ_44/∂x_σ = +α²/2r⁴, without ∂ and with the wrong sign; (7c) Φ = −(α/2)[1 + B²/r²] without the
1/r.

Not formalized here: the light deflection 2α/Δ ("durch eine einfache Rechnung" from (5)); the equations of motion
(7), (7a), (9), (7b) and their orders; the energy and area laws (8), (10) as consequences of the motion (they are
premises of `EqBracket` and `Eq11`); the change of time variable to s√(1 − 2A) before (7c); the perihelion integral,
(12), (13), (14) and the numbers of p. 839.

Also not formalized here: that (1) and (3) do not determine the g_μν, and the assumption that their solutions go over
into one another by transformations of determinant 1 (p. 832); the successive approximation to quantities of order n, and
that the four properties 1 to 4 fix the coordinate system (p. 833).
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4 Filter Topology Asymptotics

/-- p. 833, (4b): the two forms agree, −δ_ρσ + α(∂²r/∂x_ρ∂x_σ − δ_ρσ/r) = −δ_ρσ − α x_ρ x_σ / r³, wherever r ≠ 0. -/
def Eq4b : Prop :=
  ∀ (α : ℝ) (x : Pt), rr x ≠ 0 → ∀ ρ σ : Fin 4, ρ ≠ 3 → σ ≠ 3 →
    -(if ρ = σ then (1 : ℝ) else 0) + α * (pd2 rr ρ σ x - (if ρ = σ then 1 else 0) / rr x) = g4b α x ρ σ

/-- p. 833, the four conditions that (4b) satisfies, each exactly: 1. no component depends on x₄; 2. a linear
orthogonal spatial substitution x = O x′ (O orthogonal, O₄₄ = 1, O_ρ4 = O_4ρ = 0) carries (4b) into itself: the
transformed g′(x′) = Oᵀ g(O x′) O (`gpull`, leg 6) is (4b) at x′; 3. g_ρ4 = g_4ρ = 0; 4. "im Unendlichen" (as
r → ∞) the g_μν tend to (4). -/
def Cond4b : Prop :=
  ∀ α : ℝ,
    (∀ (x : Pt) (t : ℝ), g4b α (Function.update x 3 t) = g4b α x)
    ∧ (∀ O : Matrix (Fin 4) (Fin 4) ℝ, O.transpose * O = 1 → (∀ i, i ≠ 3 → O i 3 = 0 ∧ O 3 i = 0) → O 3 3 = 1 →
        ∀ y, Nov11.gpull (g4b α) (fun z => O.mulVec z) y = g4b α y)
    ∧ (∀ (x : Pt) (ρ : Fin 4), ρ ≠ 3 → g4b α x ρ 3 = 0 ∧ g4b α x 3 ρ = 0)
    ∧ (∀ μ ν, Tendsto (fun x => g4b α x μ ν) (comap rr atTop) (𝓝 (eta4 μ ν)))

/-- p. 833, "Daß (3) in Gliedern erster Ordnung erfüllt ist, sieht man sogleich": |g_μν| is −1 at α = 0 and its
first-order part vanishes; exactly, |g_μν| = −(1 − α²/r²), so (3) fails in the second order. -/
def Eq3_first : Prop :=
  ∀ x : Pt, rr x ≠ 0 →
    (g4b 0 x).det = -1
    ∧ HasDerivAt (fun α => (g4b α x).det) 0 0
    ∧ ∀ α : ℝ, (g4b α x).det = -(1 - α ^ 2 / rr x ^ 2)

/-- p. 833, the field equations (1) "in erster Näherung": wherever r ≠ 0, the left side of (1) for (4b) is 0 at
α = 0 and its first-order part is 0; "sukzessive durch Σ_α ∂Γ^α_μν/∂x_α, Σ_α ∂[μν, α]/∂x_α ersetzt werden kann, wobei
α nur von 1—3 läuft": Σ_α ∂Γ^α_μν/∂x_α has the same first-order part, 0, and Σ_{α=1}^{3} ∂[μν, α]/∂x_α vanishes
for every α. -/
def Eq1_first : Prop :=
  ∀ x : Pt, rr x ≠ 0 → ∀ μ ν : Fin 4,
    L16a (g4b 0) μ ν x = 0
    ∧ HasDerivAt (fun α => L16a (g4b α) μ ν x) 0 0
    ∧ HasDerivAt (fun α => ∑ a, pd (Γ (g4b α) μ ν a) a x) 0 0
    ∧ ∀ α : ℝ, ∑ a : Fin 3, pd (br (g4b α) μ ν a.castSucc) a.castSucc x = 0

/-- p. 834, (6a) "in erster Näherung", with x_τ/r³ (printed x_τ/r²): for ρ, σ, τ = 1, 2, 3, Γ^τ_ρσ is 0 at α = 0 and
its first-order part is −(δ_ρσ x_τ/r³ − (3/2) x_ρ x_σ x_τ / r⁵) (per unit α). -/
def Eq6a : Prop :=
  ∀ x : Pt, rr x ≠ 0 → ∀ ρ σ τ : Fin 4, ρ ≠ 3 → σ ≠ 3 → τ ≠ 3 →
    Γ (g4b 0) ρ σ τ x = 0
    ∧ HasDerivAt (fun α => Γ (g4b α) ρ σ τ x)
        (-((if ρ = σ then 1 else 0) * x τ / rr x ^ 3 - 3 / 2 * (x ρ * x σ * x τ) / rr x ^ 5)) 0

/-- p. 834, (6b): for σ = 1, 2, 3, Γ^σ_44 and Γ^4_4σ are 0 at α = 0 with first-order part −(1/2) x_σ/r³; and
"Diejenigen Komponenten, in welchen der Index 4 einmal oder dreimal auftritt, verschwinden": exactly, for every α. -/
def Eq6b : Prop :=
  ∀ x : Pt, rr x ≠ 0 →
    (∀ σ : Fin 4, σ ≠ 3 →
      Γ (g4b 0) 3 3 σ x = 0 ∧ Γ (g4b 0) 3 σ 3 x = 0
      ∧ HasDerivAt (fun α => Γ (g4b α) 3 3 σ x) (-(1 / 2) * x σ / rr x ^ 3) 0
      ∧ HasDerivAt (fun α => Γ (g4b α) 3 σ 3 x) (-(1 / 2) * x σ / rr x ^ 3) 0)
    ∧ ∀ (α : ℝ) (μ ν σ : Fin 4),
      Odd ((if μ = 3 then 1 else 0) + (if ν = 3 then 1 else 0) + (if σ = 3 then 1 else 0) : ℕ) →
      Γ (g4b α) μ ν σ x = 0

/-- p. 835: in the last field equation, Σ_σ ∂Γ^σ_44/∂x_σ + Σ_στ Γ^σ_4τ Γ^τ_4σ = 0, the second sum is α²/(2r⁴) up to
quantities of third order. So the equation gives Σ_σ ∂Γ^σ_44/∂x_σ = −α²/(2r⁴); the print has +α²/(2r⁴). -/
def Eq835 : Prop :=
  ∀ x : Pt, rr x ≠ 0 →
    (fun α => ∑ σ, ∑ τ, Γ (g4b α) 3 τ σ x * Γ (g4b α) 3 σ τ x - α ^ 2 / (2 * rr x ^ 4)) =o[𝓝 0] (fun α => α ^ 2)

/-- p. 835, (6c), Γ^σ_44 = −(α/2)(x_σ/r³)(1 − α/r):
* Σ_σ ∂Γ^σ_44/∂x_σ = −α²/(2r⁴) exactly, wherever r ≠ 0;
* with the Σ Γ Γ of (4b), the last field equation holds up to quantities of third order;
* its first-order part is (6b);
* "Hieraus folgern wir mit Rücksicht auf (6b) und die Symmetrieeigenschaften unserer Lösung": a symmetric Γ^σ_44 =
  x_σ f(r) (f differentiable for r > 0) with Σ_σ ∂Γ^σ_44/∂x_σ = −α²/(2r⁴) is (6c) up to a term c x_σ/r³, c constant
  (which (6b) fixes only to first order). -/
def Eq6c : Prop :=
  (∀ (α : ℝ) (x : Pt), rr x ≠ 0 → ∑ σ, pd (Γ6c α σ) σ x = -(α ^ 2 / (2 * rr x ^ 4)))
  ∧ (∀ x : Pt, rr x ≠ 0 →
      (fun α => ∑ σ, pd (Γ6c α σ) σ x + ∑ σ, ∑ τ, Γ (g4b α) 3 τ σ x * Γ (g4b α) 3 σ τ x) =o[𝓝 0] (fun α => α ^ 2))
  ∧ (∀ x : Pt, rr x ≠ 0 → ∀ σ : Fin 4, σ ≠ 3 → HasDerivAt (fun α => Γ6c α σ x) (-(1 / 2) * x σ / rr x ^ 3) 0)
  ∧ ∀ (α : ℝ) (f : ℝ → ℝ), (∀ t, 0 < t → DifferentiableAt ℝ f t) →
      (∀ x : Pt, rr x ≠ 0 → ∑ σ, pd (fun y => xs y σ * f (rr y)) σ x = -(α ^ 2 / (2 * rr x ^ 4))) →
      ∃ c : ℝ, ∀ t, 0 < t → f t = -(α / 2) / t ^ 3 * (1 - α / t) + c / t ^ 3

/-- p. 837: the bracket of (7b), 1 + α/r + 2u² − 3(dr/ds)², becomes 1 − 2A + 3B²/r² when its first-order terms are
replaced by (8), ½u² − α/(2r) = A with u² = (dr² + r² dφ²)/ds² of (8a), and (10), r² dφ/ds = B. Pointwise, with
`dr` = dr/ds and `dφ` = dφ/ds at one instant. -/
def EqBracket : Prop :=
  ∀ (α A B r dr dφ : ℝ), r ≠ 0 →
    1 / 2 * (dr ^ 2 + r ^ 2 * dφ ^ 2) - α / (2 * r) = A → r ^ 2 * dφ = B →
    1 + α / r + 2 * (dr ^ 2 + r ^ 2 * dφ ^ 2) - 3 * dr ^ 2 = 1 - 2 * A + 3 * B ^ 2 / r ^ 2

/-- p. 837, (7c): with Φ = −(α/(2r))[1 + B²/r²] (`Phi7c`), −∂Φ/∂x_ν = −(α/2)(x_ν/r³)(1 + 3B²/r²) for ν = 1, 2, 3,
the force of the bracket 1 − 2A + 3B²/r² once s√(1 − 2A) is the time variable and B is rescaled (that step is not
formalized). -/
def Eq7c : Prop :=
  ∀ (α B : ℝ) (x : Pt), rr x ≠ 0 → ∀ ν : Fin 4, ν ≠ 3 →
    -pd (fun y => Phi7c α B (rr y)) ν x = -(α / 2) * x ν / rr x ^ 3 * (1 + 3 * B ^ 2 / rr x ^ 2)

/-- p. 837, (11): along a motion with (dr² + r² dφ²)/ds² = 2A − 2Φ (Φ of (7c)) and (10), r² dφ/ds = B ≠ 0, let the
orbit be x = 1/r = X(φ) as a function of the angle. Then (dx/dφ)² = 2A/B² + (α/B²) x − x² + α x³. Here r, φ are
functions of s with derivatives `dr`, `dφ` at s, and `dX` is the derivative of X at φ(s). -/
def Eq11 : Prop :=
  ∀ (α A B : ℝ) (r φ X : ℝ → ℝ) (s dr dφ dX : ℝ), 0 < r s → B ≠ 0 →
    HasDerivAt r dr s → HasDerivAt φ dφ s → HasDerivAt X dX (φ s) → (∀ s', X (φ s') = 1 / r s') →
    dr ^ 2 + r s ^ 2 * dφ ^ 2 = 2 * A - 2 * Phi7c α B (r s) → r s ^ 2 * dφ = B →
    dX ^ 2 = 2 * A / B ^ 2 + α / B ^ 2 * X (φ s) - X (φ s) ^ 2 + α * X (φ s) ^ 3

end Einstein1915.Nov18
