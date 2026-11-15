import EinsteinFormal.Grundlage1916.Defs33

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 17, pp. 808–809, leg 33

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 17 "Die Erhaltungssätze im allgemeinen Falle": every display of
pp. 808–809 from (52a) to (56), as printed (pp. 808, 809), with the sentences between them quoted in the docstrings, and
the last sentences of § 16 that announce them. § 17 opens on p. 808 after § 16's "Dies soll im folgenden dargetan
werden" and ends on p. 809, where § 18 opens.

Readings, stated once:
* Indices and layer as in leg 32: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4. Γ^τ_{μν} is leg 29's `Gam45 g μ ν τ y`;
  g^{μν} is `gup`; √−g is `sqrtg`; the left side of (52) is leg 31's `div51 g σ μ y` (the upper index first), its
  right side leg 32's `rhs52`; t^α_σ is leg 31's `t49 g κ α σ y` and T^α_σ any array `T α σ y` (the upper index first,
  both); T = T^μ_μ is leg 32's `laue`. The bracket of (52a) is `P52a g σ μ α`, its left side `div52a g σ μ`.
* The summation convention of p. 781 is written out: in (52a) α, β and λ are summed, σ and μ are free; in the rows
  after it, from "die Operation ∂/∂x_σ" on, α, σ, β, λ and δ are summed where they occur and μ is free.
  ∂²/∂x_a∂x_b of a function F is `pd2 F a b` (∂/∂x_a taken first: in (52a) ∂/∂x_α, then "die Operation ∂/∂x_σ");
  ∂³g^{αβ}/∂x_α∂x_β∂x_μ is `pd (pd2 (g^{αβ}) α β) μ`. The factors −½ and ¼ of the rows stand outside the derivatives,
  as printed.
* The contribution (the print's "Beiträge", "im Beitrage des dritten Gliedes", p. 808) of one term of a round bracket is
  the row with the bracket reduced to that term, with its sign; the contributions of the three terms add up to the row
  where the terms are C² (a step of the proofs of `Eq54` and `Eq55`, not stated separately).
* "bei der von uns getroffenen Koordinatenwahl" is √−g = 1 on an open set U, the second row of (52) and (53). "(52)" on
  U is its first row for all σ, μ at every point of U (`div51 g σ μ y = rhs52 g κ T σ μ y`), with √−g = 1 on U.
* "(56)" is the vanishing of Σ_σ ∂(t^σ_μ + T^σ_μ)/∂x_σ, the derivative of the sum t^σ_μ + T^σ_μ: no regularity of T is
  assumed. "(49a)" for t + T is leg 31's `Eq49a` (V a box [a, b], x₄ = `Fin.snoc y s`) with t^α_μ + T^α_μ for t^α_σ.
* "Der stärkste Grund für die Wahl der vorstehenden Gleichungen" (§ 16, p. 808) is read through leg 32's family
  B_{μν} = −κ(T_{μν} − λ g_{μν} T), in its mixed form `rhs52lam` (`EqWhyHalf`, unprinted).
* Regularity, carried inline where a clause needs it. The first clauses of `Eq52a` and of `EqSecond809` and all of
  `EqRow808` take no hypothesis on g; the second clause of `Eq52a` takes g C² with det g ≠ 0 on an open set U, no
  symmetry; `EqCancel808` takes g C³ with det g ≠ 0 on U, no symmetry; the second clause of `EqSecond809` takes g
  symmetric on U and no differentiability, its third clause g C¹ with √−g = 1 on U; `Eq54`, the last clause of
  `EqSecond809` and the first clause of `Eq55` take g C³ and symmetric with det g ≠ 0 on U; the second clause of `Eq55`,
  `Eq56`, `Eq49aTotal` and the first clause of `EqWhyHalf` take g C³ and symmetric with √−g = 1 on U (det g ≠ 0
  follows). T has no regularity and no symmetry assumed, except that the second conjunct of the first clause of
  `EqWhyHalf` has the Laue scalar differentiable at the point as the premise of an implication; its conservation
  conjunct takes no regularity of T. The fields `gE` and (4) of the last clauses of `Eq55` and `EqWhyHalf` are C^∞ on
  the whole space (stated in Lean for `gE`; (4) is constant).

Not formalized here: "leicht" and "Man sieht dies am einfachsten" (judgements); the names in "Erhaltungssätzen des
Impulses und der Energie" and "Gesamtenergiekomponenten von Materie und Gravitationsfeld"; a region V other than a box
(as in leg 31); the rows of § 18 on p. 809 (leg 34); "Der stärkste Grund" as a ranking of the reasons for the choice of
the equations (§ 16, p. 808, a judgement: `EqWhyHalf` reads the reason through the λ family, not the ranking).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2)
open scoped ContDiff

/-- (52a), p. 808, "Die Gleichung (52) ist leicht so umzuformen, daß auf der rechten Seite das zweite Glied wegfällt.
Man verjünge (52) nach den Indizes μ und σ und subtrahiere die so erhaltene, mit ½ δ_μ^σ multiplizierte Gleichung von
(52). Es ergibt sich ∂/∂x_α(g^{σβ} Γ^α_{μβ} − ½ δ_μ^σ g^{λβ} Γ^α_{λβ}) = −κ(t_μ^σ + T_μ^σ)": for every g, κ, T and x,
the contraction over σ = μ of the right side of (52) is κ(t + T), and the right side minus ½ δ^σ_μ times it is
−κ(t^σ_μ + T^σ_μ) (the second term "wegfällt"); where g is C² with det g ≠ 0 on an open set U, at x ∈ U the left
side of (52a) is the left side of (52) minus ½ δ^σ_μ times its contraction, and for every κ and T the first row of
(52) holds for all σ, μ at x if and only if (52a) does (A ↦ A − ½ δ tr A is its own inverse). -/
def Eq52a : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt),
    ∑ l, rhs52 g κ T l l x = κ * (∑ α, t49 g κ α α x + laue T x)
    ∧ ∀ σ μ, rhs52 g κ T σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ l, rhs52 g κ T l l x
        = -κ * (t49 g κ σ μ x + T σ μ x))
  ∧ ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) → (∀ y ∈ U, (g y).det ≠ 0) → ∀ x ∈ U,
      (∀ σ μ, div52a g σ μ x = div51 g σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ l, div51 g l l x)
      ∧ ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
          (∀ σ μ, div51 g σ μ x = rhs52 g κ T σ μ x) ↔ ∀ σ μ, div52a g σ μ x = -κ * (t49 g κ σ μ x + T σ μ x)

/-- p. 808, "An dieser Gleichung bilden wir die Operation ∂/∂x_σ. Es ist ∂²/∂x_α∂x_σ (g^{σβ} Γ^α_{μβ}) = −½ ∂²/∂x_α∂x_σ
[g^{σβ} g^{αλ}(∂g_{μλ}/∂x_β + ∂g_{βλ}/∂x_μ − ∂g_{μβ}/∂x_λ)]": for every g, every point and every μ, with α, σ, β and λ
summed (Γ^α_{μβ} = −g^{αλ}[μβ, λ], the bracket in the print's order; −½ comes out of the derivatives with no
differentiability). -/
def EqRow808 : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (μ : Fin 4),
    ∑ α, ∑ σ, pd2 (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z) α σ x
      = -(1 / 2) * ∑ α, ∑ σ, pd2 (fun z => ∑ β, ∑ l, gup (g z) σ β * gup (g z) α l
          * (pd (fun w => g w μ l) β z + pd (fun w => g w β l) μ z - pd (fun w => g w μ β) l z)) α σ x

/-- p. 808, "Das erste und das dritte Glied der runden Klammer liefern Beiträge, die einander wegheben, wie man erkennt,
wenn man im Beitrage des dritten Gliedes die Summationsindizes α und σ einerseits, β und λ andererseits vertauscht":
where g is C³ with det g ≠ 0 on an open set U (no symmetry), at x ∈ U, for every μ, the contributions of the first
and the third term of the round bracket of the row after (52a), the third with its sign, add up to 0 (stated without
the common factor −½). After the
renaming the third contribution has ∂²/∂x_σ∂x_α where the first has ∂²/∂x_α∂x_σ: the cancellation uses the symmetry
of second derivatives. -/
def EqCancel808 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) → (∀ y ∈ U, (g y).det ≠ 0) → ∀ x ∈ U, ∀ μ,
      ∑ α, ∑ σ, pd2 (fun z => ∑ β, ∑ l, gup (g z) σ β * gup (g z) α l * pd (fun w => g w μ l) β z) α σ x
        + ∑ α, ∑ σ, pd2 (fun z => ∑ β, ∑ l, gup (g z) σ β * gup (g z) α l * -pd (fun w => g w μ β) l z) α σ x = 0

/-- (54), p. 808, "Das zweite Glied läßt sich nach (31) umformen, so daß man erhält ∂²/∂x_α∂x_σ (g^{σβ} Γ^α_{μβ})
= ½ ∂³g^{αβ}/∂x_α∂x_β∂x_μ": where g is C³ and symmetric with det g ≠ 0 on an open set U, at x ∈ U, for every μ. -/
def Eq54 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) → ∀ x ∈ U, ∀ μ,
      ∑ α, ∑ σ, pd2 (fun z => ∑ β, gup (g z) σ β * Gam45 g μ β α z) α σ x
        = 1 / 2 * ∑ α, ∑ β, pd (pd2 (fun z => gup (g z) α β) α β) μ x

/-- p. 808, "Das zweite Glied der linken Seite von (52a) liefert zunächst −½ ∂²/∂x_α∂x_μ (g^{λβ} Γ^α_{λβ})", p. 809,
"oder ¼ ∂²/∂x_α∂x_μ [g^{λβ} g^{αδ}(∂g_{δλ}/∂x_β + ∂g_{δβ}/∂x_λ − ∂g_{λβ}/∂x_δ)]. Das vom letzten Glied der runden
Klammer herrührende Glied verschwindet wegen (29) bei der von uns getroffenen Koordinatenwahl. Die beiden anderen lassen
sich zusammenfassen und liefern wegen (31) zusammen −½ ∂³g^{αβ}/∂x_α∂x_β∂x_μ": for every g, every point and every μ,
the contribution of the second term of (52a), ∂²/∂x_α∂x_σ(−½ δ_μ^σ g^{λβ} Γ^α_{λβ}) summed over α and σ, is the first
row; where g is symmetric on an open set U, at x ∈ U the first row is the "oder" row (the print's g_{δλ}, g_{δβ} for
the g_{λδ}, g_{βδ} of Γ; no differentiability); where g is C¹ with √−g = 1 on U, at x ∈ U the contribution of the last
term of the round bracket is 0 (g^{λβ} ∂g_{λβ}/∂x_δ = 0 on U, by (29)); where g is C³ and symmetric with det g ≠ 0 on
U, at x ∈ U the contributions of the other two are −½ ∂³g^{αβ}/∂x_α∂x_β∂x_μ. -/
def EqSecond809 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (μ : Fin 4),
    ∑ α, ∑ σ, pd2 (fun z => -(1 / 2) * (if σ = μ then 1 else 0) * ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α σ x
      = -(1 / 2) * ∑ α, pd2 (fun z => ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α μ x)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    ∀ x ∈ U, ∀ μ,
      -(1 / 2) * ∑ α, pd2 (fun z => ∑ l, ∑ β, gup (g z) l β * Gam45 g l β α z) α μ x
        = 1 / 4 * ∑ α, pd2 (fun z => ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ
            * (pd (fun w => g w δ l) β z + pd (fun w => g w δ β) l z - pd (fun w => g w l β) δ z)) α μ x)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → (∀ y ∈ U, sqrtg g y = 1) → ∀ x ∈ U, ∀ μ,
      1 / 4 * ∑ α, pd2 (fun z => ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * -pd (fun w => g w l β) δ z) α μ x = 0)
  ∧ ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) → ∀ x ∈ U, ∀ μ,
      1 / 4 * ∑ α, pd2 (fun z => ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ
          * (pd (fun w => g w δ l) β z + pd (fun w => g w δ β) l z)) α μ x
        = -(1 / 2) * ∑ α, ∑ β, pd (pd2 (fun z => gup (g z) α β) α β) μ x

/-- (55), p. 809, "so daß mit Rücksicht auf (54) die Identität ∂²/∂x_α∂x_σ (g^{σβ} Γ^α_{μβ} − ½ δ_μ^σ g^{λβ} Γ^α_{λβ})
≡ 0 besteht": where g is C³ and symmetric with det g ≠ 0 on an open set U, at x ∈ U, for every μ, ∂/∂x_σ of the left
side of (52a), summed over σ, is the left side of (55), and (unprinted) that is −¼ ∂²/∂x_α∂x_μ (g^{λβ} g^{αδ}
∂g_{λβ}/∂x_δ), the contribution of the last term of the "oder" row; where g is C³ and symmetric with √−g = 1 on U, the
left side of (55) is 0 at every x ∈ U for every μ, whatever the field equations; and (unprinted) for the field `gE`,
diag(−1, −1, −1, e^{x₄}) (C^∞, symmetric, det g = −e^{x₄}), it is −¼ e^{−x₄} at μ = 4 at every point: an identity "bei
der von uns getroffenen Koordinatenwahl", not for every field. -/
def Eq55 : Prop :=
  (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) → ∀ x ∈ U, ∀ μ,
      ∑ σ, pd (div52a g σ μ) σ x = ∑ α, ∑ σ, pd2 (P52a g σ μ α) α σ x
      ∧ ∑ α, ∑ σ, pd2 (P52a g σ μ α) α σ x
        = -(1 / 4) * ∑ α, pd2 (fun z => ∑ l, ∑ β, ∑ δ, gup (g z) l β * gup (g z) α δ * pd (fun w => g w l β) δ z) α μ x)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, sqrtg g y = 1) → ∀ x ∈ U, ∀ μ, ∑ α, ∑ σ, pd2 (P52a g σ μ α) α σ x = 0)
  ∧ (∀ μ ν, ContDiff ℝ ∞ (fun z => gE z μ ν)) ∧ (∀ z μ ν, gE z μ ν = gE z ν μ)
  ∧ (∀ z, (gE z).det = -Real.exp (z 3))
  ∧ ∀ z, ∑ α, ∑ σ, pd2 (P52a gE σ 3 α) α σ z = -(1 / 4) * Real.exp (-z 3)

/-- (56), p. 809, "Aus (55) und (52a) folgt ∂(t_μ^σ + T_μ^σ)/∂x_σ = 0. Aus unseren Feldgleichungen der Gravitation geht
also hervor, daß den Erhaltungssätzen des Impulses und der Energie Genüge geleistet ist", and § 16, p. 808, "Der
stärkste Grund für die Wahl der vorstehenden Gleichungen liegt aber darin, daß sie zur Folge haben, daß für die
Komponenten der Totalenergie Erhaltungsgleichungen (des Impulses und der Energie) gelten, welche den Gleichungen (49)
und (49a) genau entsprechen. Dies soll im folgenden dargetan werden", the part (49): where g is C³ and symmetric with
√−g = 1 on an open set U and the first row of (52) holds on U, κ ≠ 0, for every T (no regularity, no symmetry), at
every x ∈ U, Σ_σ ∂(t^σ_μ + T^σ_μ)/∂x_σ = 0 for every μ, (49) with t^σ_μ + T^σ_μ for t^σ_μ; and (unprinted) T is then C¹
on U (t^σ_μ + T^σ_μ is −1/κ times the left side of (52a) there). -/
def Eq56 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, sqrtg g y = 1) → ∀ κ : ℝ, κ ≠ 0 → ∀ (T : Fin 4 → Fin 4 → Pt → ℝ),
    (∀ y ∈ U, ∀ σ μ, div51 g σ μ y = rhs52 g κ T σ μ y) →
      (∀ x ∈ U, ∀ μ, ∑ σ, pd (fun z => t49 g κ σ μ z + T σ μ z) σ x = 0)
      ∧ ∀ α σ, ContDiffOn ℝ 1 (T α σ) U

/-- p. 809, "Man sieht dies am einfachsten nach der Betrachtung ein, die zu Gleichung (49a) führt; nur hat man hier an
Stelle der Energiekomponenten t_μ^σ des Gravitationsfeldes die Gesamtenergiekomponenten von Materie und
Gravitationsfeld einzuführen", and the part (49a) of the § 16 sentence quoted at `Eq56`: for V the box [a, b] and an
open set U containing V × [s₀ − r, s₀ + r] on which g is C³ and symmetric with √−g = 1 and the first row of (52) holds,
κ ≠ 0, for every T, (49a) holds for t^α_μ + T^α_μ for every μ: the x₄-derivative at s₀ of ∫_V (t^4_μ + T^4_μ) dV is the
sum over the six faces of ±∫(t^i_μ + T^i_μ) dS, + on the face x_i = a_i, − on x_i = b_i (as leg 31's `Eq49a`). -/
def Eq49aTotal : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ : Fin 4)
    (a b : Fin 3 → ℝ) (s₀ r : ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, sqrtg g y = 1) → κ ≠ 0 → a ≤ b → 0 < r →
    (∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc (s₀ - r) (s₀ + r), (Fin.snoc y s : Pt) ∈ U) →
    (∀ y ∈ U, ∀ σ ν, div51 g σ ν y = rhs52 g κ T σ ν y) →
    HasDerivAt (fun s => ∫ y in Set.Icc a b, (t49 g κ 3 μ (Fin.snoc y s : Pt) + T 3 μ (Fin.snoc y s : Pt)))
      (∑ i : Fin 3, ((∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (t49 g κ i.castSucc μ (Fin.snoc (i.insertNth (a i) z) s₀ : Pt)
              + T i.castSucc μ (Fin.snoc (i.insertNth (a i) z) s₀ : Pt)))
          - ∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (t49 g κ i.castSucc μ (Fin.snoc (i.insertNth (b i) z) s₀ : Pt)
              + T i.castSucc μ (Fin.snoc (i.insertNth (b i) z) s₀ : Pt)))) s₀

/-- Unprinted: a reading of § 16's "Der stärkste Grund für die Wahl der vorstehenden Gleichungen" (p. 808, quoted at
`Eq56`) through leg 32's family B_{μν} = −κ(T_{μν} − λ g_{μν} T), a tensor equation for every λ (`EqNotByRelativity`).
Where g is C³ and symmetric with √−g = 1 on an open set U, κ ≠ 0, and the mixed form of the λ-system holds on U
(`rhs52lam`), for every T and every x ∈ U: the current t^σ_μ + T^σ_μ − (½ − λ) δ^σ_μ T is conserved; and where the Laue
scalar T is differentiable at x, Σ_σ ∂(t^σ_μ + T^σ_μ)/∂x_σ = (½ − λ) ∂T/∂x_μ, so at λ = ½ the total energy is
conserved for every solution (by the first part, with no differentiability of T), and at λ ≠ ½, at a point where T is
differentiable, exactly when ∂T/∂x_μ = 0. At λ = ¼ the field (4) with T^σ_μ = ¼ δ^σ_μ x₁ (`TQ`) satisfies the first
row of the λ-system everywhere for every κ ≠ 0 (its second row, √−g = 1, holds for (4); the left side of (52) and
t^α_σ vanish there, legs 32 and 31), and Σ_σ ∂(t^σ_1 + T^σ_1)/∂x_σ = ¼ at every point. -/
def EqWhyHalf : Prop :=
  (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, sqrtg g y = 1) → ∀ κ : ℝ, κ ≠ 0 → ∀ (lam : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
    (∀ y ∈ U, ∀ σ μ, div51 g σ μ y = rhs52lam g κ lam T σ μ y) → ∀ x ∈ U, ∀ μ,
      ∑ σ, pd (fun z => t49 g κ σ μ z + T σ μ z - (1 / 2 - lam) * (if σ = μ then 1 else 0) * laue T z) σ x = 0
      ∧ (DifferentiableAt ℝ (laue T) x →
          ∑ σ, pd (fun z => t49 g κ σ μ z + T σ μ z) σ x = (1 / 2 - lam) * pd (laue T) μ x))
  ∧ ∀ κ : ℝ, κ ≠ 0 →
      (∀ z σ μ, div51 flatMetric σ μ z = rhs52lam flatMetric κ (1 / 4) TQ σ μ z)
      ∧ ∀ z, ∑ σ, pd (fun w => t49 flatMetric κ σ 0 w + TQ σ 0 w) σ z = 1 / 4

end Einstein1916.Grundlage
