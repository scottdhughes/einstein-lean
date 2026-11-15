import EinsteinFormal.Grundlage1916.Defs32

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 16, pp. 807–808, leg 32

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 16 "Allgemeine Fassung der Feldgleichungen der Gravitation": the
displays (52) and (53) of pp. 807–808, as printed (pp. 807, 808), with footnote 1) of p. 807 and the surrounding prose
quoted in the docstrings; the two Newtonian displays that open the section are not formalized (below). § 16 opens at the
top of p. 807 and ends on p. 808 with "Dies soll im folgenden dargetan werden"; § 17 opens on p. 808.

Readings, stated once:
* Indices and layer as in leg 31: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4. Γ^τ_{μν} is leg 29's `Gam45 g μ ν τ y`;
  g^{μν} is `gup`; √−g is `sqrtg`; the left side of the first row of (47), and of (53), is leg 30's `row47`; the left
  side of (51), and of (52), is leg 31's `div51 g σ μ y` (the upper index first); t^α_σ is leg 31's `t49 g κ α σ y`
  (κ ≠ 0); B_{μν} is leg 28's `B44`. The summation convention of p. 781 is written out.
* The energy tensor of matter T^α_σ is any array of functions `T α σ y` (the upper index first, as `t49`), with no
  regularity and no symmetry assumed: § 16 specifies no regularity, and the symmetry it requires ("zu einem
  symmetrischen kovarianten Tensor gehören wird", p. 807; the footnote's "sollen symmetrische Tensoren sein") is not
  imposed; `EqFootnote807` shows the two symmetries one and `EqTSymForced` that (53) forces them. T_{στ} is `Tlow` = Σ_α
  g_{ατ} T^α_σ, the footnote read with g_{ατ} for the print's g_{στ}; T^{αβ} is `Tup` = Σ_σ g^{σβ} T^α_σ; T = T^μ_μ is
  `laue`.
* "(52)" at a point is its first row for all σ, μ (`div51 g σ μ x = rhs52 g κ T σ μ x`), "(53)" its first row for all
  μ, ν (`row47 g x μ ν = rhs53 g κ T μ ν x`); the systems (52) and (53) on a set U add √−g = 1 at every point of U.
* A change of coordinates is a bijection e : Pt ≃ Pt, x′ = e(x), with Jacobian `jac e y`; g′ is the law (11) of g and
  T′ the law of mixed tensors (13) of T: T′^τ_σ at e(y) is `mixed2 (jac e y) (Matrix.of fun a b => T b a y) σ τ`
  (leg 22's `mixed2`, the covariant index first), as for t^α_σ in leg 31's `EqNoTensor`.
* "die Tensorgleichung" is read two ways (`EqTensorGl`): the system (52) is carried into every system with √−g = 1, T′
  the law (13) of T; and literally, its left side obeying the law (13), which fails.
* "durch das Relativitätspostulat allein nicht gerechtfertigt" is read through the family B_{μν} = −κ(T_{μν}
  − λ g_{μν} T), λ a constant (`EqNotByRelativity`).
* Regularity, carried inline where a clause needs it. The first part of `Eq53`, the second parts of `Eq53Nov25` and
  `EqNotByRelativity` take g C² on an open set U, symmetric with det g ≠ 0 there; the second part of `Eq53` takes g C²
  and symmetric on U and derives det g ≠ 0 from √−g = 1; the first part of `Eq53Nov25` takes g symmetric with det g ≠ 0
  on U and no differentiability; `EqTSymForced` takes g symmetric on an open set containing the point, no
  differentiability, and det g ≠ 0 at the point for its second clause; the pointwise clauses of `EqFootnote807` and
  `EqLaue807` take det g ≠ 0 at the point (and g symmetric there for the clause on symmetry), their laws det J ≠ 0 and
  no determinant or symmetry hypothesis on g; the first part of `EqTensorGl` and the first part of `EqNotByRelativity`
  take the hypotheses of leg 28's `Eq44Tensor` (on the whole space), the first with √−g = 1 on U and at its image; the
  last parts of `Eq53` and `EqNotByRelativity` have no hypothesis on g, and the scalar law of `EqLaue807` involves no g
  at all. The fields of the second part of `EqTensorGl` are C^∞ on the whole space.

Not formalized here: the two displays Δφ = 0 and Δφ = 4πκϱ of p. 807, Newton's field equation and Poisson's equation
recalled as the term of comparison ("der Newtonschen Theorie zu vergleichen"), comparison equations whose physical
interpretation is not formalized; "wobei ϱ die Dichte der Materie bedeutet" (p. 807, the identification of ϱ that goes
with them); "Die spezielle Relativitätstheorie hat zu dem Ergebnis geführt, daß die träge Masse nichts anderes ist als
Energie" (physics); "Wie dieser Energietensor (entsprechend der Dichte ϱ in der Poissonschen Gleichung) in die
Feldgleichungen der Gravitation einzuführen ist, lehrt das Gleichungssystem (51)" and the complete system and its total
mass ("ein vollständiges System (z. B. das Sonnensystem)"), the physical reason for the sums t^σ_μ + T^σ_μ, whose result
is the definition `rhs52`; the names "die gesuchten allgemeinen Feldgleichungen der Gravitation in gemischter Form",
"Energietensor der Materie" and "Lauescher Skalar"; "Der stärkste Grund für die Wahl der vorstehenden Gleichungen … Dies
soll im folgenden dargetan werden" (§ 17); the footnote as printed, g_{στ} T_σ^α = T_{στ} (σ summed on the left and free
on the right: no well-formed component equation); the reason for the factor −2κ of (49), "Der Grund der Einführung des
Faktors −2κ wird später deutlich werden" (footnote 1) of p. 805, excluded from leg 31 with "§ 16"): (52) is where
t^σ_μ + T^σ_μ first stand under one factor −κ, the κ of (49) (`rhs52`), a reading, not a statement.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open scoped ContDiff

/-- Footnote 1) of p. 807, "g_{στ} T_σ^α = T_{στ} und g^{σβ} T_σ^α = T^{αβ} sollen symmetrische Tensoren sein", read with
g_{ατ} for the print's g_{στ}, and the sentence it annotates, "einen Energietensor der Materie T_σ^α einzuführen haben,
der wie die Energiekomponenten t_σ^α [Gleichungen (49) und (50)] des Gravitationsfeldes gemischten Charakter haben
wird, aber zu einem symmetrischen kovarianten Tensor gehören wird": at a point y with det g ≠ 0, T^α_σ = g^{ατ} T_{στ}
(T^α_σ is recovered from T_{στ}) and T^{αβ} = g^{σβ} g^{ατ} T_{στ}; where g is moreover symmetric at y, T_{στ} is
symmetric if and only if T^{αβ} is (the two requirements are one); and where T^α_σ obeys the law (13) under a matrix J
with det J ≠ 0 and g the law (11), T_{στ} obeys (11) and T^{αβ} the law (9) (`contra2`), with no hypothesis on g
beyond its law (11). -/
def EqFootnote807 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt), (g y).det ≠ 0 →
    (∀ α σ, T α σ y = ∑ τ, gup (g y) α τ * Tlow g T σ τ y)
    ∧ (∀ α β, Tup g T α β y = ∑ σ, ∑ τ, gup (g y) σ β * gup (g y) α τ * Tlow g T σ τ y)
    ∧ ((∀ μ ν, g y μ ν = g y ν μ) →
        ((∀ σ τ, Tlow g T σ τ y = Tlow g T τ σ y) ↔ ∀ α β, Tup g T α β y = Tup g T β α y)))
  ∧ ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ) (y y' : Pt)
      (J : Matrix (Fin 4) (Fin 4) ℝ), J.det ≠ 0 → g' y' = Matrix.of (cov2 J (g y)) →
      (∀ τ σ, T' τ σ y' = mixed2 J (Matrix.of fun a b => T b a y) σ τ) →
        (∀ σ τ, Tlow g' T' σ τ y' = cov2 J (Matrix.of fun a b => Tlow g T a b y) σ τ)
        ∧ ∀ α β, Tup g' T' α β y' = contra2 J (Matrix.of fun a b => Tup g T a b y) α β

/-- p. 807, "wobei T = T_μ^μ gesetzt ist (Lauescher Skalar)": at a point with det g ≠ 0, T (`laue`) is g^{στ} T_{στ};
and T is a scalar: where T^α_σ obeys the law (13) under a matrix J with det J ≠ 0, T′ = T. -/
def EqLaue807 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt), (g y).det ≠ 0 →
    laue T y = ∑ σ, ∑ τ, gup (g y) σ τ * Tlow g T σ τ y)
  ∧ ∀ (T T' : Fin 4 → Fin 4 → Pt → ℝ) (y y' : Pt) (J : Matrix (Fin 4) (Fin 4) ℝ), J.det ≠ 0 →
      (∀ τ σ, T' τ σ y' = mixed2 J (Matrix.of fun a b => T b a y) σ τ) → laue T' y' = laue T y

/-- (52), p. 807, "Man erhält so statt (51) die Tensorgleichung ∂/∂x_α(g^{σβ} Γ^α_{μβ}) = −κ[(t_μ^σ + T_μ^σ) − ½ δ_μ^σ
(t + T)], √−g = 1, wobei T = T_μ^μ gesetzt ist (Lauescher Skalar)"; pp. 807–808, "Dies sind die gesuchten allgemeinen
Feldgleichungen der Gravitation in gemischter Form. An Stelle von (47) ergibt sich daraus rückwärts das System" (53),
p. 808, "∂Γ^α_{μν}/∂x_α + Γ^α_{μβ} Γ^β_{να} = −κ(T_{μν} − ½ g_{μν} T), √−g = 1": where g is C² and symmetric with
det g ≠ 0 on an open set U and κ ≠ 0, for every T, at each x ∈ U the first row of (52) for all σ, μ holds if and only if
the first row of (53) holds for all μ, ν; where g is C² and symmetric on U and κ ≠ 0, for every T, the system (52) on U
holds if and only if the system (53) does, and (53) on U if and only if B_{μν} = −κ(T_{μν} − ½ g_{μν} T) and √−g = 1 on
U; with T = 0 the right side of (52) is that of (51) and the right side of (53) is 0, so (52) is (51) and (53) is
(47) ("statt (51)", "An Stelle von (47)"). -/
def Eq53 : Prop :=
  (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ x ∈ U,
      (∀ σ μ, div51 g σ μ x = rhs52 g κ T σ μ x) ↔ ∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ (T : Fin 4 → Fin 4 → Pt → ℝ),
      ((∀ x ∈ U, (∀ σ μ, div51 g σ μ x = rhs52 g κ T σ μ x) ∧ sqrtg g x = 1)
          ↔ ∀ x ∈ U, (∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x) ∧ sqrtg g x = 1)
      ∧ ((∀ x ∈ U, (∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x) ∧ sqrtg g x = 1)
          ↔ ∀ x ∈ U, (∀ μ ν, B44 g x μ ν = rhs53 g κ T μ ν x) ∧ sqrtg g x = 1))
  ∧ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (x : Pt),
      (∀ σ μ, rhs52 g κ (fun _ _ _ => 0) σ μ x
        = -κ * (t49 g κ σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ α, t49 g κ α α x))
      ∧ ∀ μ ν, rhs53 g κ (fun _ _ _ => 0) μ ν x = 0

/-- Unprinted: (53) forces the symmetry that footnote 1) of p. 807 requires. Where g is symmetric on an open set U
containing x, the left side of (53) is symmetric in μ, ν at x; where moreover det g ≠ 0 at x and κ ≠ 0, the first row
of (53) at x for all μ, ν implies that T_{μν} and T^{αβ} are symmetric at x, for every T. -/
def EqTSymForced : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), IsOpen U → x ∈ U →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
      (∀ μ ν, row47 g x μ ν = row47 g x ν μ)
      ∧ ((g x).det ≠ 0 → ∀ κ : ℝ, κ ≠ 0 → ∀ (T : Fin 4 → Fin 4 → Pt → ℝ),
          (∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x) →
            (∀ μ ν, Tlow g T μ ν x = Tlow g T ν μ x) ∧ ∀ α β, Tup g T α β x = Tup g T β α x)

/-- Unprinted: (53) is the field equation (6) of 25 November 1915 and B_{μν} = −κ(T_{μν} − ½ g_{μν} T) its (2a), with
T_{μν} of footnote 1) of p. 807 for the 1915 T_im. Where g is symmetric with det g ≠ 0 on an open set U, at x ∈ U, for
every κ and T, the first row of (53) for all μ, ν holds if and only if (6) of 25 November holds at x (leg 3's `L16a` on
the left, leg 4's `scal` for T), and for κ ≠ 0 if and only if T_{μν} at x is the T_im that (6) assigns (`T6`, leg 4's
`Eq6_T`); where g is moreover C² on U, B_{μν} = −κ(T_{μν} − ½ g_{μν} T) at x holds if and only if (2a) of 25 November
holds there (the contraction of the Riemann tensor of 4 November, `ricci`, on the left), and for κ ≠ 0 if and only if
T_{μν} at x is `T2a` (leg 4's `Eq2a_T`). -/
def Eq53Nov25 : Prop :=
  (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ x ∈ U,
      ((∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x)
        ↔ ∀ i m, Einstein1915.Nov4.L16a g i m x
            = -κ * (Tlow g T i m x - 1 / 2 * g x i m * Einstein1915.Nov25.scal g (Tlow g T) x))
      ∧ (κ ≠ 0 → ((∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x)
          ↔ ∀ i m, Tlow g T i m x = Einstein1915.Nov25.T6 g κ i m x)))
  ∧ ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ x ∈ U,
      ((∀ μ ν, B44 g x μ ν = rhs53 g κ T μ ν x)
        ↔ ∀ i m, Einstein1915.Nov4.ricci g i m x
            = -κ * (Tlow g T i m x - 1 / 2 * g x i m * Einstein1915.Nov25.scal g (Tlow g T) x))
      ∧ (κ ≠ 0 → ((∀ μ ν, B44 g x μ ν = rhs53 g κ T μ ν x)
          ↔ ∀ i m, Tlow g T i m x = Einstein1915.Nov25.T2a g κ i m x))

/-- p. 807, "Man erhält so statt (51) die Tensorgleichung" (52), read two ways. First, the system (52) is carried into
every system with √−g = 1: where (52) and √−g = 1 hold on an open set U, for every change of coordinates e (C³ with C³
inverse, g C², symmetric and det g ≠ 0 everywhere, g′ the law (11) of g: the hypotheses of leg 28's `Eq44Tensor`) with
√−g′ = 1 at the image of U and T′ the law (13) of T, the first row of (52) holds for g′, T′ at every point e(y), y ∈ U,
for every κ ≠ 0. Second, its left side is no mixed tensor: the constant field (4) (`flatMetric`) and the same field in
the system K₁ of leg 31's `EqNoTensor` (`flatPull sqz`) both have √−g = 1 and satisfy the first row of (52) with T = 0
everywhere, for every κ ≠ 0; ∂/∂x_α(g^{σβ} Γ^α_{μβ}) is 0 everywhere in K₀ and has trace 2 everywhere in K₁, and it
does not obey the law (13) under this substitution (so neither does the right side, equal to it there). -/
def EqTensorGl : Prop :=
  (∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ) (e : Pt ≃ Pt) (U : Set Pt) (κ : ℝ),
    ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) → (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) →
    (∀ z τ σ, T' τ σ (e z) = mixed2 (jac e z) (Matrix.of fun a b => T b a z) σ τ) →
    IsOpen U → κ ≠ 0 → (∀ y ∈ U, (∀ σ μ, div51 g σ μ y = rhs52 g κ T σ μ y) ∧ sqrtg g y = 1) →
    (∀ y ∈ U, sqrtg g' (e y) = 1) →
    ∀ y ∈ U, ∀ σ μ, div51 g' σ μ (e y) = rhs52 g' κ T' σ μ (e y))
  ∧ (∀ z, sqrtg flatMetric z = 1) ∧ (∀ z, sqrtg (flatPull sqz) z = 1)
  ∧ (∀ κ : ℝ, κ ≠ 0 → ∀ z σ μ, div51 flatMetric σ μ z = rhs52 flatMetric κ (fun _ _ _ => 0) σ μ z
      ∧ div51 (flatPull sqz) σ μ z = rhs52 (flatPull sqz) κ (fun _ _ _ => 0) σ μ z)
  ∧ (∀ z σ μ, div51 flatMetric σ μ z = 0) ∧ (∀ z, ∑ σ, div51 (flatPull sqz) σ σ z = 2)
  ∧ ¬ ∀ z σ τ, div51 (flatPull sqz) τ σ (sqz.symm z)
      = mixed2 (jac sqz.symm z) (Matrix.of fun a b => div51 flatMetric b a z) σ τ

/-- p. 808, "Es muß zugegeben werden, daß diese Einführung des Energietensors der Materie durch das
Relativitätspostulat allein nicht gerechtfertigt wird; deshalb haben wir sie im vorigen aus der Forderung abgeleitet,
daß die Energie des Gravitationsfeldes in gleicher Weise gravitierend wirken soll, wie jegliche Energie anderer Art":
for every constant λ, B_{μν} + κ(T_{μν} − λ g_{μν} T) obeys the law (11) under the hypotheses of leg 28's `Eq44Tensor`
with T′ the law (13) of T (a tensor equation for every λ); where g is C² and symmetric with det g ≠ 0 on an open set U
and κ ≠ 0, at x ∈ U the first row of (53) with λ for ½ holds for all μ, ν if and only if ∂/∂x_α(g^{σβ} Γ^α_{μβ})
= −κ[(t^σ_μ + T^σ_μ) − ½ δ^σ_μ t − λ δ^σ_μ T] for all σ, μ, for every T; and for κ ≠ 0 that right side is the right
side of (52), the right side of (51) with t^σ_μ + T^σ_μ for t^σ_μ, at every point for every T if and only if λ = ½. -/
def EqNotByRelativity : Prop :=
  (∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ) (e : Pt ≃ Pt) (y : Pt) (κ lam : ℝ),
    ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) → (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) →
    (∀ z τ σ, T' τ σ (e z) = mixed2 (jac e z) (Matrix.of fun a b => T b a z) σ τ) →
    ∀ μ ν, B44 g' (e y) μ ν - rhs53lam g' κ lam T' μ ν (e y)
      = cov2 (jac e y) (Matrix.of fun a b => B44 g y a b - rhs53lam g κ lam T a b y) μ ν)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ (lam : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ x ∈ U,
      (∀ μ ν, row47 g x μ ν = rhs53lam g κ lam T μ ν x) ↔ ∀ σ μ, div51 g σ μ x = rhs52lam g κ lam T σ μ x)
  ∧ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ lam : ℝ), κ ≠ 0 →
      ((∀ (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) (σ μ : Fin 4), rhs52lam g κ lam T σ μ x = rhs52 g κ T σ μ x)
        ↔ lam = 1 / 2)

end Einstein1916.Grundlage
