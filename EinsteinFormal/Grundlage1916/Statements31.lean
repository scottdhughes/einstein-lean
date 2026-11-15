import EinsteinFormal.Grundlage1916.Defs31

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 15, pp. 804–806, leg 31

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 15 "Hamiltonsche Funktion für das Gravitationsfeld,
Impulsenergiesatz": every display of pp. 804–806, as printed (pp. 804, 805, 806), with the sentences between them that
carry a mathematical claim quoted in the docstrings, the others named in the list of what is not formalized. § 15 opens
on p. 804 after the last lines of § 14 and ends at the foot of p. 806 with (51); § 16 opens on p. 807.

Readings, stated once:
* Indices: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4. Γ^τ_{μν} is leg 29's `Gam45 g μ ν τ y` = −{μν, τ}; g^{μν} is
  `gup`; √−g is `sqrtg`; the left side of the first row of (47) is leg 30's `row47`; B_{μν} is leg 28's `B44`. The
  summation convention of p. 781 is written out.
* "H als Funktion der g^{μν} und der g^{μν}_σ": H at a point is a function of a matrix G (for g^{μν}) and an array D
  (`D σ μ ν` for g^{μν}_σ) as independent variables, the jet of the 4 November 1915 paper (leg 3): H is `LagJ G D`,
  Γ^σ_{μν} is `ΓJ G D μ ν σ`, ∂g_{mn}/∂x_c is `dlow G D c m n` (from the g^{μν}_c by (31)). Along a field the jet at y
  is
  (`gup (g y)`, `gdu g · y`) and H there is `H47a g y` (`EqH47a`).
* δ is the derivative at ε = 0 along a line of jets (G + εH, D + εE), with G, D, H, E symmetric in the indices of
  g^{μν}; δΓ^β_{να} and δ(g^{μν} Γ^β_{να}) are the derivatives (`deriv`) of those functions along the line. ∂H/∂g^{μν}
  and ∂H/∂g^{μν}_σ are the coefficients of the first variation that are symmetric in μ, ν; they exist (the 4 November
  paper's (19), (19a), leg 3) and are unique (`Eq48`).
* (47a), δ{∫H dτ} = 0 with the variations vanishing on the boundary, is not formalized as an integral principle (nor
  was (17) of 4 November in leg 3); its Euler–Lagrange expression is the left side of (47b), with ∂H/∂g^{μν} and
  ∂H/∂g^{μν}_α any symmetric coefficient fields of the first variation along the field (`Eq47b`). Of the third row
  √−g = 1 two readings are stated: imposed after a free variation, (47b) with (48) is the first row of (47) for every
  field, so (47b) with √−g = 1 is (47) ("was zu beweisen war", `Eq47b`); imposed on the variation, to first order
  Σ g_{μν} δg^{μν} = 0 (Jacobi's formula), stationarity at a point against every such δg^{μν} gives only
  (row47)_{μν} = c g_{μν}, which a field with √−g = 1 satisfies everywhere without satisfying (47) (`EqConstrained`;
  pointwise, the passage from the integral not formalized).
* t^α_σ is `t49 g κ α σ` (the upper index first), for κ ≠ 0, with (48) substituted in (49). "(49)" is the vanishing of
  Σ_α ∂t^α_σ/∂x_α.
* (49a): V is a box [a, b] of the three-dimensional space of x₁, x₂, x₃ (`Set.Icc a b`; Mathlib's divergence theorem is
  stated for boxes), x₄ the fourth coordinate (`Fin.snoc y s`), dV and dS Lebesgue measure ("im Sinne der euklidischen
  Geometrie"); on the face x_i = a_i of the box the inward normal has α_i = 1, on x_i = b_i α_i = −1, the other cosines
  0, so the right side of (49a) is the sum over the six faces. t^α_σ is C¹ on an open set containing V × [s₀ − r, s₀ +
  r]
  for some r > 0, and (49) is assumed on V × {s₀} only.
* "kein Tensor": the constant field (4) of a system K₀ and the same field in the system K₁ whose points x′ have K₀
  coordinates `sqz x′` (`flatPull sqz`); both have √−g = 1 and satisfy (47) everywhere; the law of mixed tensors is
  leg 22's `mixed2` (the covariant index first).
* Regularity, carried inline where a clause needs it. The field clauses take fields C¹ (C² where second derivatives
  occur) on an open set with g symmetric and g ≠ 0 there, except the second part of `Eq51`, which derives g ≠ 0 from √−g
  = 1; `Eq49a` takes four functions C¹ on an open set containing the slab; the tensor law of `Eq49Unimodular` takes the
  hypotheses of leg 28's `Eq44Tensor` (on the whole space). The jet clauses state their own hypotheses on G and D
  (symmetry, det G ≠ 0); `EqDeltaH804` states D, H and E symmetric without needing them (its proof uses only G symmetric
  and det G ≠ 0, `eqDeltaH804_general`). The first part of `EqCancel805` has no hypothesis; the second part of `Eq50` is
  a field clause for any g and y; the clauses on fixed examples (`EqNoTensor`, the third parts of `Eq50` and
  `EqConstrained`) are unconditional. The fields of `EqConstrained` and `EqNoTensor` are C^∞ on the whole space.

Not formalized here: the integral principle (47a) and its passage to (47b) in either reading; "Der Grund der Einführung
des Faktors −2κ wird später deutlich werden" (footnote 1) of p. 805; § 16); the names "Erhaltungssatz des Impulses und
der Energie", "in üblicher Fassung", „Energiekomponenten“; a region V other than a box; "einer lebendigen Erfassung
unseres Gegenstandes besonders dienlich" (a judgement); "ist es am bequemsten, sie in folgender Hamiltonscher Form zu
schreiben" (p. 804, a judgement); in the constrained reading, the constancy of c (the contracted Bianchi identity).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd dlow ΓJ LagJ Lag t20a rhs20b)
open scoped ContDiff

/-- (47a), p. 804, "H = g^{μν} Γ^α_{μβ} Γ^β_{να}", and "Zu diesem Zweck betrachten wir H als Funktion der g^{μν} und der
g^{μν}_σ": where g is C¹ and symmetric with g ≠ 0 on an open set U, H at y ∈ U (`H47a`) is the jet function `LagJ` at
g^{μν} = `gup (g y)`, g^{μν}_σ = `gdu g σ y`, and (unprinted) the 𝔏 of (17) of 4 November 1915 (leg 3's `Lag`). -/
def EqH47a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ y ∈ U, H47a g y = LagJ (gup (g y)) (fun σ => gdu g σ y) ∧ H47a g y = Lag g y

/-- The two rows for δH on p. 804, "Dann ist zunächst δH = Γ^α_{μβ} Γ^β_{να} δg^{μν} + 2g^{μν} Γ^α_{μβ} δΓ^β_{να}
= −Γ^α_{μβ} Γ^β_{να} δg^{μν} + 2Γ^α_{μβ} δ(g^{μν} Γ^β_{να})": along every line of symmetric jets through a jet with
G symmetric and det G ≠ 0, H has the derivative of the first row, and the first row equals the second. -/
def EqDeltaH804 : Prop :=
  ∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 →
    (∀ μ ν, G μ ν = G ν μ) → (∀ σ μ ν, D σ μ ν = D σ ν μ) →
    ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
    (∀ μ ν, H μ ν = H ν μ) → (∀ σ μ ν, E σ μ ν = E σ ν μ) →
      HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun c a b => D c a b + ε * E c a b))
        (∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
          + 2 * ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * ΓJ G D μ β α
              * deriv (fun ε : ℝ => ΓJ (G + ε • H) (fun c a b => D c a b + ε * E c a b) ν α β) 0) 0
      ∧ ∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
          + 2 * ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * ΓJ G D μ β α
              * deriv (fun ε : ℝ => ΓJ (G + ε • H) (fun c a b => D c a b + ε * E c a b) ν α β) 0
        = -∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
          + 2 * ∑ α, ∑ μ, ∑ β, ΓJ G D μ β α
              * deriv (fun ε : ℝ => ∑ ν, (G + ε • H) μ ν
                  * ΓJ (G + ε • H) (fun c a b => D c a b + ε * E c a b) ν α β) 0

/-- p. 804, "Nun ist aber δ(g^{μν} Γ^β_{να}) = −½ δ[g^{μν} g^{βλ}(∂g_{νλ}/∂x_α + ∂g^{αλ}/∂x_ν − ∂g_{αν}/∂x_λ)]": with
∂g_{αλ}/∂x_ν in the middle (`rhs804`) the two sides are equal as functions of every jet with D symmetric, so their
variations are equal; as printed, with ∂g^{αλ}/∂x_ν (`rhs804p`), the variations differ along a line of symmetric jets
through a jet with G symmetric and det G ≠ 0. -/
def EqDeltaGGam : Prop :=
  (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ σ μ ν, D σ μ ν = D σ ν μ) →
    ∀ μ α β, ∑ ν, G μ ν * ΓJ G D ν α β = rhs804 G D μ α β)
  ∧ ∃ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (H : Matrix (Fin 4) (Fin 4) ℝ)
      (E : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 ∧ (∀ μ ν, G μ ν = G ν μ) ∧ (∀ σ μ ν, D σ μ ν = D σ ν μ) ∧
      (∀ μ ν, H μ ν = H ν μ) ∧ (∀ σ μ ν, E σ μ ν = E σ ν μ) ∧
      ∃ μ α β, deriv (fun ε : ℝ => ∑ ν, (G + ε • H) μ ν
          * ΓJ (G + ε • H) (fun c a b => D c a b + ε * E c a b) ν α β) 0
        ≠ deriv (fun ε : ℝ => rhs804p (G + ε • H) (fun c a b => D c a b + ε * E c a b) μ α β) 0

/-- p. 805, "Die aus den beiden letzten Termen der runden Klammer hervorgehenden Terme sind von verschiedenem Vorzeichen
und gehen auseinander … durch Vertauschung der Indizes μ und β hervor. Sie heben einander im Ausdruck für δH weg, weil
sie mit der bezüglich der Indizes μ und β symmetrischen Größe Γ^α_{μβ} multipliziert werden. Es bleibt also nur das
erste Glied der runden Klammer zu berücksichtigen, so daß man mit Rücksicht auf (31) erhält": the sum from the last two
terms (`XJ`) changes sign under μ ↔ β at every jet; its contribution to δH is 0 along every line (D symmetric): the
derivative along the line of the whole contraction Σ Γ^α_{μβ} `XJ`^{μβ}_α, which is identically 0; by (31), g^{μν}
g^{βλ} ∂g_{νλ}/∂x_α = −g^{μβ}_α (G symmetric, det G ≠ 0), so the variation of the first term is ½ δg^{μβ}_α along every
line with H symmetric. -/
def EqCancel805 : Prop :=
  (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (α μ β : Fin 4), XJ G D α μ β = -XJ G D α β μ)
  ∧ (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ σ μ ν, D σ μ ν = D σ ν μ) →
      ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
      HasDerivAt (fun ε : ℝ => ∑ α, ∑ μ, ∑ β,
        ΓJ G D μ β α * XJ (G + ε • H) (fun c a b => D c a b + ε * E c a b) α μ β) 0 0)
  ∧ (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 → (∀ μ ν, G μ ν = G ν μ) →
      ∀ α μ β, ∑ ν, ∑ l, G μ ν * G β l * dlow G D α ν l = -D α μ β)
  ∧ (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 → (∀ μ ν, G μ ν = G ν μ) →
      ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ μ ν, H μ ν = H ν μ) → ∀ α μ β,
      HasDerivAt (fun ε : ℝ => -(1 / 2) * ∑ ν, ∑ l, (G + ε • H) μ ν * (G + ε • H) β l
          * dlow (G + ε • H) (fun c a b => D c a b + ε * E c a b) α ν l)
        (1 / 2 * E α μ β) 0)

/-- p. 805, "δH = −Γ^α_{μβ} Γ^β_{να} δg^{μν} − Γ^α_{μβ} δg^{μβ}_α": with + before the second term, H has this derivative
along every line of symmetric jets through a jet with G symmetric and det G ≠ 0 (the 4 November paper's (19), leg 3);
as printed, with −, it does not. -/
def EqDeltaH805 : Prop :=
  (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 →
    (∀ μ ν, G μ ν = G ν μ) → (∀ σ μ ν, D σ μ ν = D σ ν μ) →
    ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
    (∀ μ ν, H μ ν = H ν μ) → (∀ σ μ ν, E σ μ ν = E σ ν μ) →
      HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun c a b => D c a b + ε * E c a b))
        (-∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
          + ∑ α, ∑ μ, ∑ β, ΓJ G D μ β α * E α μ β) 0)
  ∧ ¬ (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 →
    (∀ μ ν, G μ ν = G ν μ) → (∀ σ μ ν, D σ μ ν = D σ ν μ) →
    ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
    (∀ μ ν, H μ ν = H ν μ) → (∀ σ μ ν, E σ μ ν = E σ ν μ) →
      HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun c a b => D c a b + ε * E c a b))
        (-∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
          - ∑ α, ∑ μ, ∑ β, ΓJ G D μ β α * E α μ β) 0)

/-- (48), p. 805, "Es ist also ∂H/∂g^{μν} = −Γ^α_{μβ} Γ^β_{να}, ∂H/∂g^{μν}_σ = Γ^σ_{μν}": at a jet with G symmetric and
det G ≠ 0 and D symmetric, these are coefficients of the first variation along every line of symmetric jets, and the
only ones symmetric in μ, ν. -/
def Eq48 : Prop :=
  ∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 →
    (∀ μ ν, G μ ν = G ν μ) → (∀ σ μ ν, D σ μ ν = D σ ν μ) →
    (∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ μ ν, H μ ν = H ν μ) → (∀ σ μ ν, E σ μ ν = E σ ν μ) →
      HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun c a b => D c a b + ε * E c a b))
        (∑ μ, ∑ ν, (-∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β) * H μ ν
          + ∑ σ, ∑ μ, ∑ ν, ΓJ G D μ ν σ * E σ μ ν) 0)
    ∧ ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ μ ν, A μ ν = A ν μ) → (∀ σ μ ν, B σ μ ν = B σ ν μ) →
      (∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ μ ν, H μ ν = H ν μ) → (∀ σ μ ν, E σ μ ν = E σ ν μ) →
        HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun c a b => D c a b + ε * E c a b))
          (∑ μ, ∑ ν, A μ ν * H μ ν + ∑ σ, ∑ μ, ∑ ν, B σ μ ν * E σ μ ν) 0) →
      (∀ μ ν, A μ ν = -∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β) ∧ ∀ σ μ ν, B σ μ ν = ΓJ G D μ ν σ

/-- (47b), p. 805, "Die Ausführung der Variation in (47a) ergibt zunächst das Gleichungssystem
∂/∂x_α(∂H/∂g^{μν}_α) − ∂H/∂g^{μν} = 0, welches wegen (48) mit (47) übereinstimmt, was zu beweisen war": where g is C²
and symmetric with g ≠ 0 on an open set U, and at every point of U the symmetric `A μ ν` and `B α μ ν` are ∂H/∂g^{μν}
and ∂H/∂g^{μν}_α (coefficients of the first variation of H along every line of symmetric jets through the jet of g),
the left side of (47b) is the left side of the first row of (47) on U; where moreover √−g = 1 on U, (47b) on U holds if
and only if B_{μν} = 0 on U, which there is (47). -/
def Eq47b : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (A : Fin 4 → Fin 4 → Pt → ℝ) (B : Fin 4 → Fin 4 → Fin 4 → Pt → ℝ),
    (∀ y ∈ U, ∀ μ ν, A μ ν y = A ν μ y) → (∀ y ∈ U, ∀ α μ ν, B α μ ν y = B α ν μ y) →
    (∀ y ∈ U, ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ μ ν, H μ ν = H ν μ) → (∀ α μ ν, E α μ ν = E α ν μ) →
      HasDerivAt (fun ε : ℝ => LagJ (gup (g y) + ε • H) (fun c a b => gdu g c y a b + ε * E c a b))
        (∑ μ, ∑ ν, A μ ν y * H μ ν + ∑ α, ∑ μ, ∑ ν, B α μ ν y * E α μ ν) 0) →
    (∀ x ∈ U, ∀ μ ν : Fin 4, ∑ α, pd (B α μ ν) α x - A μ ν x = row47 g x μ ν)
    ∧ ((∀ x ∈ U, sqrtg g x = 1) →
        ((∀ x ∈ U, ∀ μ ν : Fin 4, ∑ α, pd (B α μ ν) α x - A μ ν x = 0) ↔ ∀ x ∈ U, ∀ μ ν, B44 g x μ ν = 0))

/-- (47a) with "√−g = 1" imposed on the variation (unprinted reading): by Jacobi's formula the variation of the
determinant of the g^{μν} along G⁻¹ + εh is det(G⁻¹) Σ g_{μν} h^{μν} (G = the g_{μν}, symmetric, det G ≠ 0), so to
first order the admissible δg^{μν} = h are those with Σ g_{μν} h^{μν} = 0; a symmetric E (the left side of (47b))
annihilates every admissible symmetric h if and only if E = c g for a number c; and a field, C^∞, symmetric, with
√−g = 1 everywhere, has its first row of (47) annihilating every admissible h at every point and nonzero at every
point, so the constrained reading of (47a) does not give (47). -/
def EqConstrained : Prop :=
  (∀ (G h : Matrix (Fin 4) (Fin 4) ℝ), G.det ≠ 0 → (∀ μ ν, G μ ν = G ν μ) →
      HasDerivAt (fun ε : ℝ => (G⁻¹ + ε • h).det) ((G⁻¹).det * ∑ μ, ∑ ν, G μ ν * h μ ν) 0)
  ∧ (∀ (G E : Matrix (Fin 4) (Fin 4) ℝ), G.det ≠ 0 → (∀ μ ν, G μ ν = G ν μ) → (∀ μ ν, E μ ν = E ν μ) →
      ((∀ h : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, h μ ν = h ν μ) → ∑ μ, ∑ ν, G μ ν * h μ ν = 0 →
          ∑ μ, ∑ ν, E μ ν * h μ ν = 0) ↔ ∃ c : ℝ, ∀ μ ν, E μ ν = c * G μ ν))
  ∧ ∃ g : Pt → Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, ContDiff ℝ ∞ (fun z => g z μ ν)) ∧
      (∀ z μ ν, g z μ ν = g z ν μ) ∧ (∀ z, sqrtg g z = 1) ∧
      ∀ z, (∀ h : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, h μ ν = h ν μ) → ∑ μ, ∑ ν, g z μ ν * h μ ν = 0 →
          ∑ μ, ∑ ν, row47 g z μ ν * h μ ν = 0) ∧ ∃ μ ν, row47 g z μ ν ≠ 0

/-- p. 805, "Multipliziert man (47b) mit g^{μν}_σ, so erhält man, weil ∂g^{μν}_σ/∂x_α = ∂g^{μν}_α/∂x_σ und folglich
g^{μν}_σ ∂/∂x_α(∂H/∂g^{μν}_α) = ∂/∂x_α(g^{μν}_σ ∂H/∂g^{μν}_α) − ∂H/∂g^{μν}_α ∂g^{μν}_α/∂x_σ die Gleichung
∂/∂x_α(g^{μν}_σ ∂H/∂g^{μν}_α) − ∂H/∂x_σ = 0", with ∂H/∂g^{μν}_α = Γ^α_{μν} and ∂H/∂g^{μν} = −Γ^α_{μβ} Γ^β_{να} by (48):
where g is C² and symmetric with g ≠ 0 on an open set U, at x ∈ U the first two rows hold, ∂H/∂x_σ is given by the
chain rule through (48) (unprinted, the step behind "die Gleichung"), ∂/∂x_α(g^{μν}_σ Γ^α_{μν}) − ∂H/∂x_σ equals
g^{μν}_σ times the left side of the first row of (47), and it vanishes where that row does. -/
def Eq805 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ x ∈ U,
      (∀ σ α μ ν, pd (fun z => gdu g σ z μ ν) α x = pd (fun z => gdu g α z μ ν) σ x)
      ∧ (∀ σ, ∑ μ, ∑ ν, gdu g σ x μ ν * ∑ α, pd (fun z => Gam45 g μ ν α z) α x
            = ∑ α, pd (fun z => ∑ μ, ∑ ν, gdu g σ z μ ν * Gam45 g μ ν α z) α x
              - ∑ α, ∑ μ, ∑ ν, Gam45 g μ ν α x * pd (fun z => gdu g α z μ ν) σ x)
      ∧ (∀ σ, pd (H47a g) σ x
            = ∑ μ, ∑ ν, (-∑ α, ∑ β, Gam45 g μ β α x * Gam45 g ν α β x) * gdu g σ x μ ν
              + ∑ α, ∑ μ, ∑ ν, Gam45 g μ ν α x * pd (fun z => gdu g α z μ ν) σ x)
      ∧ (∀ σ, ∑ α, pd (fun z => ∑ μ, ∑ ν, gdu g σ z μ ν * Gam45 g μ ν α z) α x - pd (H47a g) σ x
            = ∑ μ, ∑ ν, gdu g σ x μ ν * row47 g x μ ν)
      ∧ ((∀ μ ν, row47 g x μ ν = 0) →
          ∀ σ, ∑ α, pd (fun z => ∑ μ, ∑ ν, gdu g σ z μ ν * Gam45 g μ ν α z) α x - pd (H47a g) σ x = 0)

/-- (49), p. 805, "∂t^α_σ/∂x_α = 0, −2κ t^α_σ = g^{μν}_σ ∂H/∂g^{μν}_α − δ^α_σ H": where g is C² and symmetric with
g ≠ 0 on an open set U and κ ≠ 0, at x ∈ U, t^α_σ (`t49`) is (unprinted) the t^λ_σ of (20a) of 4 November 1915
(leg 3's `t20a`); Σ_α ∂t^α_σ/∂x_α = −(1/2κ) Σ g^{μν}_σ (row47)_{μν}; so (49) holds where the first row of (47) does. -/
def Eq49 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U,
      (∀ α σ, t49 g κ α σ x = t20a g κ α σ x)
      ∧ (∀ σ, ∑ α, pd (t49 g κ α σ) α x = -(1 / (2 * κ)) * ∑ μ, ∑ ν, gdu g σ x μ ν * row47 g x μ ν)
      ∧ ((∀ μ ν, row47 g x μ ν = 0) → ∀ σ, ∑ α, pd (t49 g κ α σ) α x = 0)

/-- p. 806, "Es ist zu beachten, daß t^α_σ kein Tensor ist": the substitution `sqz` and its inverse are C^∞ with
Jacobian determinant 1; the field `flatPull sqz` is the constant field (4) (`flatMetric`) carried by the law (11) from
K₀ to the system K₁ = `sqz.symm`(K₀); in both systems √−g = 1 and (47) holds everywhere; for every κ ≠ 0, t^α_σ = 0
everywhere in K₀ while t^4_4 = 1/κ everywhere in K₁, and t^α_σ does not obey the law of mixed tensors (13) (`mixed2`,
`A σ α` = t^α_σ) under this substitution. -/
def EqNoTensor : Prop :=
  ContDiff ℝ ∞ sqz ∧ ContDiff ℝ ∞ sqz.symm ∧ (∀ z, (jac sqz z).det = 1)
  ∧ (∀ z, flatPull sqz (sqz.symm z) = Matrix.of (cov2 (jac sqz.symm z) (flatMetric z)))
  ∧ (∀ z, sqrtg flatMetric z = 1) ∧ (∀ z, sqrtg (flatPull sqz) z = 1)
  ∧ (∀ z μ ν, row47 flatMetric z μ ν = 0) ∧ (∀ z μ ν, row47 (flatPull sqz) z μ ν = 0)
  ∧ ∀ κ : ℝ, κ ≠ 0 →
      (∀ z α σ, t49 flatMetric κ α σ z = 0) ∧ (∀ z, t49 (flatPull sqz) κ 3 3 z = 1 / κ)
      ∧ ¬ ∀ z σ τ, t49 (flatPull sqz) κ τ σ (sqz.symm z)
            = mixed2 (jac sqz.symm z) (Matrix.of fun a b => t49 flatMetric κ b a z) σ τ

/-- p. 806, "dagegen gilt (49) für alle Koordinatensysteme, für welche √−g = 1 ist": where B_{μν} = 0 on an open set U
(the field equations in any system), in every system x′ = e(x) (e C³ with C³ inverse, g C², symmetric and g ≠ 0
everywhere, g′ the law (11) of g, the hypotheses of leg 28's `Eq44Tensor`) with √−g′ = 1 at the image of U, (49) holds
for g′ at every point e(y), y ∈ U, for every κ ≠ 0. -/
def Eq49Unimodular : Prop :=
  ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (U : Set Pt) (κ : ℝ),
    ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) → (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) →
    IsOpen U → (∀ y ∈ U, ∀ μ ν, B44 g y μ ν = 0) → (∀ y ∈ U, sqrtg g' (e y) = 1) → κ ≠ 0 →
    ∀ y ∈ U, ∀ σ, ∑ α, pd (t49 g' κ α σ) α (e y) = 0

/-- (49a), p. 806, "In der Tat liefert die Integration dieser Gleichung über ein dreidimensionales Volumen V die vier
Gleichungen d/dx₄{∫ t^4_σ dV} = ∫(t^1_σ α₁ + t^2_σ α₂ + t^3_σ α₃) dS, wobei α₁, α₂, α₃ der Richtungskosinus der nach
innen gerichteten Normale eines Flächenelementes der Begrenzung von der Größe dS (im Sinne der euklidischen Geometrie)
bedeuten": for V the box [a, b] and four functions t^α (for one σ) C¹ on an open set W containing V × [s₀ − r, s₀ + r]
with Σ_α ∂t^α/∂x_α = 0 on V × {s₀}, the x₄-derivative at s₀ of ∫_V t^4 dV is the sum over the six faces of ±∫ t^i dS,
+ on the face x_i = a_i (inward normal α_i = 1), − on x_i = b_i (α_i = −1). -/
def Eq49a : Prop :=
  ∀ (t : Fin 4 → Pt → ℝ) (W : Set Pt) (a b : Fin 3 → ℝ) (s₀ r : ℝ), a ≤ b → 0 < r → IsOpen W →
    (∀ α, ContDiffOn ℝ 1 (t α) W) →
    (∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc (s₀ - r) (s₀ + r), (Fin.snoc y s : Pt) ∈ W) →
    (∀ y ∈ Set.Icc a b, ∑ α, pd (t α) α (Fin.snoc y s₀ : Pt) = 0) →
    HasDerivAt (fun s => ∫ y in Set.Icc a b, t 3 (Fin.snoc y s : Pt))
      (∑ i : Fin 3, ((∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            t i.castSucc (Fin.snoc (i.insertNth (a i) z) s₀ : Pt))
          - ∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            t i.castSucc (Fin.snoc (i.insertNth (b i) z) s₀ : Pt))) s₀

/-- (49a) for the energy components of a field: where g is C² and symmetric with g ≠ 0 on an open set U containing
V × [s₀ − r, s₀ + r] (V the box [a, b]) and the first row of (47) holds on V × {s₀}, (49a) holds for t^α_σ (`t49`)
for every σ and κ ≠ 0. -/
def Eq49aField : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (σ : Fin 4) (a b : Fin 3 → ℝ) (s₀ r : ℝ),
    IsOpen U → (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det ≠ 0) → κ ≠ 0 → a ≤ b → 0 < r →
    (∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc (s₀ - r) (s₀ + r), (Fin.snoc y s : Pt) ∈ U) →
    (∀ y ∈ Set.Icc a b, ∀ μ ν, row47 g (Fin.snoc y s₀ : Pt) μ ν = 0) →
    HasDerivAt (fun s => ∫ y in Set.Icc a b, t49 g κ 3 σ (Fin.snoc y s : Pt))
      (∑ i : Fin 3, ((∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            t49 g κ i.castSucc σ (Fin.snoc (i.insertNth (a i) z) s₀ : Pt))
          - ∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            t49 g κ i.castSucc σ (Fin.snoc (i.insertNth (b i) z) s₀ : Pt))) s₀

/-- (50), p. 806, "oder, wegen (48), der zweiten Gleichung (47) und (34) κt^α_σ = ½ δ^α_σ g^{μν} Γ^α_{μβ} Γ^β_{να} −
g^{μν} Γ^α_{μβ} Γ^β_{νσ}": with λ for the α summed in the first term (`rhs50`), it holds wherever g is C¹ and symmetric
with g ≠ 0 on an open set, √−g = 1 not needed, and (unprinted) its right side is that of (20b) of 4 November 1915 (leg
3's `rhs20b`); read with the print's α held fixed (`lit50`, a diagnostic reading), equality at y for every α = σ forces
H = 0 at y, and for the field `flatPull sqz` (a solution of (47), `EqNoTensor`) it fails at every point for every α =
σ. -/
def Eq50 : Prop :=
  (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U, ∀ α σ, κ * t49 g κ α σ x = rhs50 g α σ x ∧ rhs50 g α σ x = rhs20b g α σ x)
  ∧ (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ α, lit50 g α α y = rhs50 g α α y) → H47a g y = 0)
  ∧ ∀ z α, lit50 (flatPull sqz) α α z ≠ rhs50 (flatPull sqz) α α z

/-- p. 806, the "gemischte" form: "Durch Multiplikation der Feldgleichungen (47) mit g^{νσ} ergeben sich diese in der
„gemischten“ Form. Beachtet man, daß g^{νσ} ∂Γ^α_{μν}/∂x_α = ∂/∂x_α(g^{νσ} Γ^α_{μν}) − ∂g^{νσ}/∂x_α Γ^α_{μν}, welche
Größe wegen (34) gleich ∂/∂x_α(g^{νσ} Γ^α_{μν}) − g^{νβ} Γ^σ_{αβ} Γ^α_{μν} − g^{σβ} Γ^ν_{βα} Γ^α_{μν}, oder (nach
geänderter Benennung der Summationsindizes) gleich ∂/∂x_α(g^{σβ} Γ^α_{μβ}) − g^{mn} Γ^σ_{mβ} Γ^β_{nμ} − g^{νσ} Γ^α_{μβ}
Γ^β_{να}. Das dritte Glied dieses Ausdrucks hebt sich weg gegen das aus dem zweiten Glied der Feldgleichungen (47)
entstehende; an Stelle des zweiten Gliedes dieses Ausdruckes läßt sich nach Beziehung (50) κ(t^σ_μ − ½ δ^σ_μ t) setzen
(t = t^α_α)": where g is C² and symmetric with g ≠ 0 on an open set U, at x ∈ U, (34) corrected, with the upper indices
of ∂g^{νσ}/∂x_α for the printed lower ones (leg 27's `Eq34Printed`), in Γ form: ∂g^{νσ}/∂x_α = g^{νβ} Γ^σ_{αβ} + g^{σβ}
Γ^ν_{βα}; the three rows; g^{νσ} times the left side of the first row of (47) is the first two terms of the third row;
−g^{mn} Γ^σ_{mβ} Γ^β_{nμ} = κ(t^σ_μ − ½ δ^σ_μ t) and κt = H, for every κ ≠ 0. -/
def EqMixed806 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ x ∈ U,
      (∀ ν σ α, pd (fun z => gup (g z) ν σ) α x
          = ∑ β, (gup (g x) ν β * Gam45 g α β σ x + gup (g x) σ β * Gam45 g β α ν x))
      ∧ (∀ σ μ, ∑ α, ∑ ν, gup (g x) ν σ * pd (fun z => Gam45 g μ ν α z) α x
          = ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ * Gam45 g μ ν α z) α x
            - ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ) α x * Gam45 g μ ν α x)
      ∧ (∀ σ μ, ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ * Gam45 g μ ν α z) α x
            - ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ) α x * Gam45 g μ ν α x
          = ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ * Gam45 g μ ν α z) α x
            - ∑ α, ∑ ν, ∑ β, gup (g x) ν β * Gam45 g α β σ x * Gam45 g μ ν α x
            - ∑ α, ∑ ν, ∑ β, gup (g x) σ β * Gam45 g β α ν x * Gam45 g μ ν α x)
      ∧ (∀ σ μ, ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ * Gam45 g μ ν α z) α x
            - ∑ α, ∑ ν, ∑ β, gup (g x) ν β * Gam45 g α β σ x * Gam45 g μ ν α x
            - ∑ α, ∑ ν, ∑ β, gup (g x) σ β * Gam45 g β α ν x * Gam45 g μ ν α x
          = div51 g σ μ x
            - ∑ m, ∑ n, ∑ β, gup (g x) m n * Gam45 g m β σ x * Gam45 g n μ β x
            - ∑ ν, ∑ α, ∑ β, gup (g x) ν σ * Gam45 g μ β α x * Gam45 g ν α β x)
      ∧ (∀ σ μ, ∑ ν, gup (g x) ν σ * row47 g x μ ν
          = div51 g σ μ x - ∑ m, ∑ n, ∑ β, gup (g x) m n * Gam45 g m β σ x * Gam45 g n μ β x)
      ∧ ∀ κ : ℝ, κ ≠ 0 →
          (∀ σ μ, -∑ m, ∑ n, ∑ β, gup (g x) m n * Gam45 g m β σ x * Gam45 g n μ β x
            = κ * (t49 g κ σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ α, t49 g κ α α x))
          ∧ κ * ∑ α, t49 g κ α α x = H47a g x

/-- (51), p. 806, "Man erhält also an Stelle der Gleichungen (47) ∂/∂x_α(g^{σβ} Γ^α_{μβ}) = −κ(t^σ_μ − ½ δ^σ_μ t),
√−g = 1": where g is C² and symmetric with g ≠ 0 on an open set U and κ ≠ 0, at each x ∈ U the first row of (51) for
all σ, μ holds if and only if the first row of (47) holds for all μ, ν; and where g is C² and symmetric on U, (51) on U
holds if and only if B_{μν} = 0 and √−g = 1 on U, which is (47) there. -/
def Eq51 : Prop :=
  (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U,
      (∀ σ μ, div51 g σ μ x = -κ * (t49 g κ σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ α, t49 g κ α α x))
        ↔ ∀ μ ν, row47 g x μ ν = 0)
  ∧ ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    ∀ κ : ℝ, κ ≠ 0 →
      ((∀ x ∈ U, (∀ σ μ, div51 g σ μ x
            = -κ * (t49 g κ σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ α, t49 g κ α α x))
          ∧ sqrtg g x = 1)
        ↔ ∀ x ∈ U, (∀ μ ν, B44 g x μ ν = 0) ∧ sqrtg g x = 1)

end Einstein1916.Grundlage
