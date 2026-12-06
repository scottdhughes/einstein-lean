import EinsteinFormal.Energiesatz1918.Defs55

/-!
# Statements: *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), (6) and the four-vector, leg 55

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 448–459 (session of 16 May
1918). § 2, p. 451: "Wir erschöpfen also alle Möglichkeiten, wenn wir so vorgehen: wir setzen zunächst ein
Koordinatensystem fest, welches außerhalb B galileisch, innerhalb B willkürlich gewählt ist, und bedienen uns dann nur
aller derjenigen Koordinatensysteme, welche mit diesem durch Lorentz-Transformationen verknüpft sind. Bezüglich dieser
Gruppe haben die 𝔘^ν_σ Tensorcharakter, und es läßt sich nach den Methoden der speziellen Relativitätstheorie dartun,
daß (J_σ) ein Vierervektor ist. Wie in der speziellen Relativitätstheorie läßt sich also setzen" (6) "J_σ = E₀
dx_σ/ds, wobei E₀ die »Ruheenergie«, dx_σ/ds die Geschwindigkeit (Vierervektor) des Systems (als Ganzes) bezeichnet.
E₀ ist gleich der Komponente J₄ bei solcher Koordinatenwahl, das J₁ = J₂ = J₃ = 0 ist" (so printed, "das" for "daß").
§ 3, p. 454: "Da die 𝔘^ν_σ für lineare Substitutionen Tensorcharakter haben". § 5, p. 457: "Wir haben in § 3 bewiesen,
daß das Integral J_σ eines in einem Galileischen Raum frei schwebenden Systems sich wie ein Vierervektor
transformiert" (the claim is § 2's, p. 451, where it is asserted, "läßt sich … dartun", and not proved); p. 458: "In
der Umgebung des Koordinatenursprungs befinde sich ein beliebiges physikalisches System, welches, als Ganzes
betrachtet, relativ zum Koordinatensystem in Ruhe sei", and the last member of (25), "M = ∫𝔘⁴₄ dx₁dx₂dx₃ = J₄ = E₀".

* The tensor character for linear substitutions: for every invertible A, every b, every field g with differentiable
  components and det g < 0 at the point, every matter array and every velocity, √−g′ = √−g/|det A| and (𝔱^ν_σ)₁,
  (𝔱^ν_σ)₂, 𝔗^ν_σ and the complexes of the field in the coordinates x′ = Ax + b are those of the old coordinates
  carried as mixed tensor densities of weight 1 (`EqLin`). Leg 53's `EqDiag` is the case A = diag(ε), ε_μ = ±1,
  where no hypothesis on g is needed.
* The four-vector: for any complex U with C¹ components that satisfies (1), Σ_ν ∂𝔘^ν_σ/∂x_ν = 0, and vanishes outside a
  region B whose cut with x₄ = t lies in the ball of radius R + c|t| about the origin, 0 ≤ c < 1 (B infinite in the time
  direction with bounded cuts, the system slower than light), and for every Lorentz transformation x′ = Λx + b that
  keeps the direction of time: J′_σ at any time t′ (the slices x′₄ = t′) is Σ_β (Λ⁻¹)_βσ J_β at any time t (`EqVec451`).
  U is any such array; that the complex of § 2 meets these hypotheses, and its composition with `EqLin`, are not stated
  here.
* (6): if J₁ = J₂ = J₃ = 0 in the first coordinates, E₀ = J₄ there and u′ = Λ(0, 0, 0, 1) is dx′/ds of a point at rest
  in them, then J′_σ = E₀ Σ_α η_σα u′_α, with dx′_α/ds lowered by the Galilean g_σα = η_σα (the form of p. 456's
  "𝔗^ν_σ = √−g g_σα (dx_α/ds)(dx_ν/ds) ρ₀"); J′_i = E₀ u′_i (i = 1, 2, 3, the coordinate differentials of the velocity
  as they stand) holds exactly when E₀ u′_i = 0, and a system with E₀ u′₁ ≠ 0 exists; J′₄² − J′₁² − J′₂² − J′₃² = E₀²
  (`Eq6`).
* (25)'s "= E₀" for a system at rest: in a static field with g_i4 = g_4i = 0 (i = 1, 2, 3), for matter with 𝔗⁴_i = 0,
  𝔘⁴_i = 0 everywhere, so J₁ = J₂ = J₃ = 0 at every time and J₄ is E₀ in the sense of p. 451's last sentence; matter at
  rest, dx/ds = (0, 0, 0, u₄), is such matter (`EqE0`).

Not formalized here: that § 5's system has a four-vector J, since its field at spatial infinity is that of a mass point,
not Galilean, as § 2 assumes; the complex of § 2 as a U of `EqVec451`; (6) in the special-relativity convention x₄ = it;
"Wir erschöpfen also alle Möglichkeiten" (that every coordinate system Galilean outside B is joined to the first by a
Lorentz transformation); transformations that reverse the direction of time; "Dies Ergebnis bedeutet deshalb eine Stütze
für unsere Auffassung des Energiesatzes" (p. 458).
-/

namespace Einstein1918.Energiesatz

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (sqrtg)

/-- "Da die 𝔘^ν_σ für lineare Substitutionen Tensorcharakter haben" (p. 454), with p. 451's "Bezüglich dieser Gruppe
haben die 𝔘^ν_σ Tensorcharakter" for the Lorentz group as a case: for every invertible A and every b, with
x′ = Ax + b, at every point x′, for every field g whose components are differentiable at x = A⁻¹(x′ − b), with
det g < 0 there, every matter array T and every velocity u (dx′/ds = A dx/ds): √−g′ = √−g/|det A|, and (𝔱^ν_σ)₁,
(𝔱^ν_σ)₂, 𝔗^ν_σ and the complexes `Ucx`, `U16` of the field g′ = `gLin A b g` are those of g carried as mixed tensor
densities of weight 1 (`ULin`). -/
def EqLin : Prop :=
  ∀ (κ lam ρ₀ : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Pt → ℝ) (u : Fin 4 → ℝ) (x : Pt),
    A.det ≠ 0 → (∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b))) → (g (A⁻¹ *ᵥ (x - b))).det < 0 →
    sqrtg (gLin A b g) x = sqrtg g (A⁻¹ *ᵥ (x - b)) / |A.det| ∧
    ∀ ν σ : Fin 4,
      t1 κ lam (gLin A b g) ν σ x = ULin A b (t1 κ lam g) ν σ x ∧
      t2 κ (gLin A b g) ν σ x = ULin A b (t2 κ g) ν σ x ∧
      Tfr (gLin A b g) (A *ᵥ u) ρ₀ ν σ x = ULin A b (Tfr g u ρ₀) ν σ x ∧
      Ucx κ lam (gLin A b g) (ULin A b T) ν σ x = ULin A b (Ucx κ lam g T) ν σ x ∧
      U16 κ lam ρ₀ (gLin A b g) (A *ᵥ u) ν σ x = ULin A b (U16 κ lam ρ₀ g u) ν σ x

/-- p. 451, "es läßt sich nach den Methoden der speziellen Relativitätstheorie dartun, daß (J_σ) ein Vierervektor ist",
and p. 457, "daß das Integral J_σ eines in einem Galileischen Raum frei schwebenden Systems sich wie ein Vierervektor
transformiert": for every complex U whose components are C¹, with (1), Σ_ν ∂𝔘^ν_σ/∂x_ν = 0, everywhere, vanishing
outside a region B whose cut with x₄ = t lies in the ball of radius R + c|t| (0 ≤ c < 1), and for every Lorentz
transformation x′ = Λx + b keeping the direction of time: for all times t and t′, J′_σ(t′) = Σ_β (Λ⁻¹)_βσ J_β(t), J′ the
J of the carried complex `ULin Λ b U` on the slice x′₄ = t′ (a covariant four-vector, the same at every time). -/
def EqVec451 : Prop :=
  ∀ (U : Fin 4 → Fin 4 → Pt → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (R c : ℝ),
    (∀ ν σ, ContDiff ℝ 1 (U ν σ)) → (∀ σ x, ∑ ν, pd (U ν σ) ν x = 0) →
    0 ≤ c → c < 1 → (∀ ν σ x, R + c * |x 3| < rad3 x → U ν σ x = 0) → Lor Λ →
    ∀ (σ : Fin 4) (t t' : ℝ), Jsig (ULin Λ b U) Set.univ σ t' = ∑ β, Λ⁻¹ β σ * Jsig U Set.univ β t

/-- (6), p. 451, "J_σ = E₀ dx_σ/ds, wobei E₀ die »Ruheenergie«, dx_σ/ds die Geschwindigkeit (Vierervektor) des Systems
(als Ganzes) bezeichnet. E₀ ist gleich der Komponente J₄ bei solcher Koordinatenwahl, das J₁ = J₂ = J₃ = 0 ist": for U
and Λ as in `EqVec451` with J₁ = J₂ = J₃ = 0 at a time t₀ in the first coordinates, E₀ = J₄ there, and u′ =
Λ(0, 0, 0, 1), the velocity dx′/ds in the new coordinates of a point at rest in the first: at all times,
(i) J′_σ = E₀ Σ_α η_σα u′_α, the velocity lowered with the Galilean values g_σα = η_σα;
(ii) for i = 1, 2, 3, J′_i = E₀ u′_i, with the velocity components as they stand, holds exactly when E₀ u′_i = 0;
(iii) J′₄² − J′₁² − J′₂² − J′₃² = E₀²;
and a system and a transformation with these properties and E₀ u′₁ ≠ 0 exist. -/
def Eq6 : Prop :=
  (∀ (U : Fin 4 → Fin 4 → Pt → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (R c t₀ : ℝ),
    (∀ ν σ, ContDiff ℝ 1 (U ν σ)) → (∀ σ x, ∑ ν, pd (U ν σ) ν x = 0) →
    0 ≤ c → c < 1 → (∀ ν σ x, R + c * |x 3| < rad3 x → U ν σ x = 0) → Lor Λ →
    (∀ i : Fin 3, Jsig U Set.univ (Fin.castSucc i) t₀ = 0) →
    ∀ t t' : ℝ,
      (∀ σ, Jsig (ULin Λ b U) Set.univ σ t' = Jsig U Set.univ 3 t * ∑ α, etaG σ α * (Λ *ᵥ uRest) α) ∧
      (∀ i : Fin 3, Jsig (ULin Λ b U) Set.univ (Fin.castSucc i) t' =
          Jsig U Set.univ 3 t * (Λ *ᵥ uRest) (Fin.castSucc i) ↔
        Jsig U Set.univ 3 t * (Λ *ᵥ uRest) (Fin.castSucc i) = 0) ∧
      Jsig (ULin Λ b U) Set.univ 3 t' ^ 2 - ∑ i : Fin 3, Jsig (ULin Λ b U) Set.univ (Fin.castSucc i) t' ^ 2 =
        Jsig U Set.univ 3 t ^ 2) ∧
  ∃ (U : Fin 4 → Fin 4 → Pt → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (R c : ℝ),
    (∀ ν σ, ContDiff ℝ 1 (U ν σ)) ∧ (∀ σ x, ∑ ν, pd (U ν σ) ν x = 0) ∧
    0 ≤ c ∧ c < 1 ∧ (∀ ν σ x, R + c * |x 3| < rad3 x → U ν σ x = 0) ∧ Lor Λ ∧
    (∀ (i : Fin 3) (t : ℝ), Jsig U Set.univ (Fin.castSucc i) t = 0) ∧
    ∀ t : ℝ, Jsig U Set.univ 3 t * (Λ *ᵥ uRest) 0 ≠ 0

/-- (25), p. 458, its last member "= J₄ = E₀", for "ein beliebiges physikalisches System, welches, als Ganzes betrachtet,
relativ zum Koordinatensystem in Ruhe sei", with p. 451's "E₀ ist gleich der Komponente J₄ bei solcher Koordinatenwahl,
das J₁ = J₂ = J₃ = 0 ist": for a static field (g independent of x₄) with g_i4 = g_4i = 0 for i = 1, 2, 3, and any matter
array T with 𝔗⁴_i = 0: 𝔘⁴_i = 0 at every point, J₁ = J₂ = J₃ = 0 at every time; and matter at rest, dx/ds =
(0, 0, 0, u₄), gives 𝔘⁴_i = 0 in (16). -/
def EqE0 : Prop :=
  ∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
    (∀ (x : Pt) (s : ℝ), g (Function.update x 3 s) = g x) →
    (∀ (x : Pt) (i : Fin 3), g x (Fin.castSucc i) 3 = 0 ∧ g x 3 (Fin.castSucc i) = 0) →
    (∀ (x : Pt) (i : Fin 3), T 3 (Fin.castSucc i) x = 0) →
    (∀ (x : Pt) (i : Fin 3), Ucx κ lam g T 3 (Fin.castSucc i) x = 0) ∧
    (∀ (i : Fin 3) (t : ℝ), Jsig (Ucx κ lam g T) Set.univ (Fin.castSucc i) t = 0) ∧
    (∀ (ρ₀ u₄ : ℝ) (x : Pt) (i : Fin 3), U16 κ lam ρ₀ g ![0, 0, 0, u₄] 3 (Fin.castSucc i) x = 0)

end Einstein1918.Energiesatz
