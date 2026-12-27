import EinsteinFormal.Elektrodynamik1905.Defs15

/-!
# Statements: § 6 of *Zur Elektrodynamik bewegter Körper* (1905), pp. 907–909

Same layout as legs 12–14 (`EinsteinFormal.Elektrodynamik1905.Statements14`): each statement is a `Prop`, proved in
`EinsteinFormal.Elektrodynamik1905.Proofs15`. Pages: pp. 907–909, every display of § 6: the six Maxwell–Hertz equations
for K (p. 907), the six rows of the transformed system (pp. 907–908) with β, the six equations the relativity principle
demands in k and the six fields with ψ(v) (p. 908), ψ(v)ψ(−v) = 1, ψ(v) = ψ(−v), ψ(v) = 1 (p. 909, printed φ) and the
six final fields (p. 909). Two prose steps with a definite mathematical content are also stated: "Wenden wir auf diese
Gleichungen die in § 3 entwickelte Transformation an" (the chain rule, `Eq907Chain`) and the footnote of p. 909 (the
example field N ≠ 0 behind "aus Symmetriegründen", `Eq909Even`).

**The fields and the transformation.** The six fields are functions `Pt → ℝ` of the point (x, y, z, t) of K, taken
differentiable (`Differentiable6`): the print's fields are smooth, and the chain rule needs this much. "Die
elektromagnetischen Vorgänge auf das … bewegte Koordinatensystem beziehen" is `ink V v F`, the value of F at the point
of K whose image under § 3's `lorentz V v` is the point q of k. The chain rule through the inverse x = β(ξ + vτ),
y = η, z = ζ, t = β(τ + vξ/V²) gives ∂/∂τ = β(∂/∂t + v ∂/∂x), ∂/∂ξ = β(∂/∂x + (v/V²) ∂/∂t), ∂/∂η = ∂/∂y,
∂/∂ζ = ∂/∂z (`Eq907Chain`); with it each row of the transformed system is a combination of the printed rows of K
(`Eq907Transformed`).

**The divergence equations, a tacit premise.** "Die Maxwell-Hertzschen Gleichungen für den leeren Raum" are printed as
six rows (`MaxwellHertz`). The X row and the L row of the transformed system need, besides them, ∂X/∂x + ∂Y/∂y + ∂Z/∂z =
0 and ∂L/∂x + ∂M/∂y + ∂N/∂z = 0 (`DivFree`), which the six rows do not imply (X = x, the other five fields 0, satisfies
the six rows with ∂X/∂x = 1; `curl_not_div`): the other four rows follow from the six alone (the mirror). The two
equations are part of what "für den leeren Raum" means (no charge, no magnetic poles) and are stated as hypotheses
wherever the transformed system is asserted.

**The relativity principle and ψ(v).** p. 908 demands that the Maxwell–Hertz equations hold in k for the fields of k
"durch ihre ponderomotorischen Wirkungen … definiert" (the third display, `MaxwellHertz6`), and infers that these fields
agree with the transformed quantities "bis auf einen … Faktor ψ(v)" (the fourth display). The inference is a premise
about physically defined quantities (two solutions of one linear system need not be proportional) and is not formalized.
What is: the fields of the fourth display satisfy the demanded equations for every ψ (`Eq908Primed`), so the principle
leaves ψ free, as the print says. "Äquivalent" (p. 908) is two-way: the converse, that the Maxwell–Hertz equations of K
follow from those of k for the fields of p. 909, is the same statement at −v, since the rule of p. 908 at −v with ψ = 1
undoes the rule at v; it is `transformed_converse`, with `prime6_inverse` and the k-divergences `primed_divFree`.

**p. 909.** "Die Umkehrung dieses Gleichungssystems, erstens durch Auflösen": the solved system is the rule of p. 908 at
−v with the factor 1/ψ(v); "zweitens durch Anwendung der Gleichungen auf die inverse Transformation …, welche durch −v
charakterisiert ist": the rule at −v with ψ(−v); "identisch sein müssen" (a premise) gives ψ(v)ψ(−v) = 1
(`Eq909Inverse`). "Aus Symmetriegründen ψ(v) = ψ(−v)" is stated through the footnote's example X = Y = Z = L = M = 0, N
≠ 0: Y′ = −ψ(v)β(v/V)N, and "bei Zeichenwechsel von v … auch Y′ sein Vorzeichen ändern muß, ohne seinen numerischen Wert
zu ändern" holds exactly when ψ(−v) = ψ(v) (`Eq909Even`); the symmetry reason itself is the premise. "Es ist also ψ(v) =
1": the two relations give ψ(v)² = 1 only, so ψ(v) = 1 or ψ(v) = −1, and ψ ≡ −1 satisfies both (leg 12's `phi_neg_one`,
the same statement). `Eq909One` states exactly that, and then the print's conclusion under two added premises the print
does not supply: ψ continuous on (−V, V) and ψ(0) = 1 (at v = 0 the rule of p. 908 is the scalar ψ(0), stated as a
conjunct, so ψ(0) = 1 is the premise that K and k at relative rest have the same fields, the premise of `Eq902Identity`
in leg 12). Leg 12's sign premise 0 < φ(v) had a reason (a length); X′ = ψ(v)X has none, so the sign form is
`psi_one_of_pos`. The three rows of p. 909 are printed with φ, the letter of § 3, where the argument is about ψ; the
statements are about ψ.

**Hypotheses.** |v| < V wherever the transformation occurs (0 < V follows); ψ ≠ 0 where the system of p. 908 is solved;
v ≠ 0 and N ≠ 0 in the footnote's example; `Differentiable6`, `MaxwellHertz` and both `DivFree` wherever the transformed
system or the k-system is asserted. Lean's x/0 = 0 and `Real.sqrt` of a negative number = 0 never enter the statements
under these hypotheses.

Not formalized: the relativity principle as a principle (its demand is the k-system, a hypothesis of the print; here
the fields of p. 908 are shown to meet it); the inference "bis auf einen … Faktor ψ(v) übereinstimmen müssen"
(above); that ψ(v) is "von ξ, η, ζ und τ unabhängig" (ψ is a real parameter); that the two inverses of p. 909 "identisch
sein müssen" (a premise of `Eq909Inverse`); the symmetry reason of the footnote (the premise of `Eq909Even`); the
sign of ψ(v) (above); the interpretation of the final equations on pp. 909–910 (the unit pole and the force in the
two systems, to the first order in v/V and exactly; the same for the "magnetomotorischen Kräfte", p. 910); §§ 7–10.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 907, first display, the six Maxwell–Hertz equations for empty space in K, "so daß gelten möge":
`MaxwellHertz V X Y Z L M N` is the six printed rows at every point, (1/V) ∂X/∂t = ∂N/∂y − ∂M/∂z,
(1/V) ∂L/∂t = ∂Y/∂z − ∂Z/∂y, (1/V) ∂Y/∂t = ∂L/∂z − ∂N/∂x, (1/V) ∂M/∂t = ∂Z/∂x − ∂X/∂z, (1/V) ∂Z/∂t = ∂M/∂x − ∂L/∂y,
(1/V) ∂N/∂t = ∂X/∂y − ∂Y/∂x (the predicate displayed; the divergence equations are not among them, see the header). -/
def Eq907Maxwell : Prop :=
  ∀ (V : ℝ) (X Y Z L M N : Pt → ℝ),
    MaxwellHertz V X Y Z L M N ↔ ∀ p : Pt,
      1 / V * pd X 3 p = pd N 1 p - pd M 2 p ∧ 1 / V * pd L 3 p = pd Y 2 p - pd Z 1 p
      ∧ 1 / V * pd Y 3 p = pd L 2 p - pd N 0 p ∧ 1 / V * pd M 3 p = pd Z 0 p - pd X 2 p
      ∧ 1 / V * pd Z 3 p = pd M 0 p - pd L 1 p ∧ 1 / V * pd N 3 p = pd X 1 p - pd Y 0 p

/-- p. 907, prose, not a display: "Wenden wir auf diese Gleichungen die in § 3 entwickelte Transformation an, indem
wir die elektromagnetischen Vorgänge auf das … bewegte Koordinatensystem beziehen". For |v| < V and a field F of K
differentiable at p = `lorentz V (−v) q`: the field referred to k takes at the image of a point the value at the
point, `ink V v F (lorentz V v p′) = F p′`; and the chain rule through the inverse transformation, x = β(ξ + vτ),
y = η, z = ζ, t = β(τ + vξ/V²): ∂F/∂τ = β(∂F/∂t + v ∂F/∂x), ∂F/∂ξ = β(∂F/∂x + (v/V²) ∂F/∂t), ∂F/∂η = ∂F/∂y,
∂F/∂ζ = ∂F/∂z, the left sides at q, the right sides at p. -/
def Eq907Chain : Prop :=
  ∀ (V v : ℝ) (F : Pt → ℝ) (q : Pt), |v| < V → DifferentiableAt ℝ F (lorentz V (-v) q) →
    (∀ p : Pt, ink V v F (lorentz V v p) = F p)
    ∧ pd (ink V v F) 3 q = beta V v * (pd F 3 (lorentz V (-v) q) + v * pd F 0 (lorentz V (-v) q))
    ∧ pd (ink V v F) 0 q = beta V v * (pd F 0 (lorentz V (-v) q) + v / V ^ 2 * pd F 3 (lorentz V (-v) q))
    ∧ pd (ink V v F) 1 q = pd F 1 (lorentz V (-v) q)
    ∧ pd (ink V v F) 2 q = pd F 2 (lorentz V (-v) q)

/-- pp. 907–908, second display of p. 907 and first of p. 908 (the six rows of the transformed system), and the
second display of p. 908, β = 1/√(1 − (v/V)²): for |v| < V, six differentiable fields satisfying the Maxwell–Hertz
equations in K and both divergence equations, at every point q of k, with X, …, N referred to k (`ink`):
(1/V) ∂X/∂τ = ∂β(N − (v/V)Y)/∂η − ∂β(M + (v/V)Z)/∂ζ,
(1/V) ∂β(Y − (v/V)N)/∂τ = ∂L/∂ζ − ∂β(N − (v/V)Y)/∂ξ,
(1/V) ∂β(Z + (v/V)M)/∂τ = ∂β(M + (v/V)Z)/∂ξ − ∂L/∂η,
(1/V) ∂L/∂τ = ∂β(Y − (v/V)N)/∂ζ − ∂β(Z + (v/V)M)/∂η,
(1/V) ∂β(M + (v/V)Z)/∂τ = ∂β(Z + (v/V)M)/∂ξ − ∂X/∂ζ,
(1/V) ∂β(N − (v/V)Y)/∂τ = ∂X/∂η − ∂β(Y − (v/V)N)/∂ξ. -/
def Eq907Transformed : Prop :=
  ∀ (V v : ℝ) (X Y Z L M N : Pt → ℝ), |v| < V → Differentiable6 X Y Z L M N →
    MaxwellHertz V X Y Z L M N → DivFree X Y Z → DivFree L M N →
    ∀ q : Pt,
      1 / V * pd (ink V v X) 3 q
        = pd (fun r => beta V v * (ink V v N r - v / V * ink V v Y r)) 1 q
          - pd (fun r => beta V v * (ink V v M r + v / V * ink V v Z r)) 2 q
      ∧ 1 / V * pd (fun r => beta V v * (ink V v Y r - v / V * ink V v N r)) 3 q
        = pd (ink V v L) 2 q - pd (fun r => beta V v * (ink V v N r - v / V * ink V v Y r)) 0 q
      ∧ 1 / V * pd (fun r => beta V v * (ink V v Z r + v / V * ink V v M r)) 3 q
        = pd (fun r => beta V v * (ink V v M r + v / V * ink V v Z r)) 0 q - pd (ink V v L) 1 q
      ∧ 1 / V * pd (ink V v L) 3 q
        = pd (fun r => beta V v * (ink V v Y r - v / V * ink V v N r)) 2 q
          - pd (fun r => beta V v * (ink V v Z r + v / V * ink V v M r)) 1 q
      ∧ 1 / V * pd (fun r => beta V v * (ink V v M r + v / V * ink V v Z r)) 3 q
        = pd (fun r => beta V v * (ink V v Z r + v / V * ink V v M r)) 0 q - pd (ink V v X) 2 q
      ∧ 1 / V * pd (fun r => beta V v * (ink V v N r - v / V * ink V v Y r)) 3 q
        = pd (ink V v X) 1 q - pd (fun r => beta V v * (ink V v Y r - v / V * ink V v N r)) 0 q
      ∧ beta V v = 1 / Real.sqrt (1 - (v / V) ^ 2)

/-- p. 908, third and fourth displays: "Das Relativitätsprinzip fordert nun, daß die Maxwell-Hertzschen Gleichungen
… auch im System k gelten" for the fields (X′, Y′, Z′) and (L′, M′, N′) of k, and "Es gelten also die Beziehungen"
X′ = ψ(v)X, L′ = ψ(v)L, Y′ = ψ(v)β(Y − (v/V)N), M′ = ψ(v)β(M + (v/V)Z), Z′ = ψ(v)β(Z + (v/V)M), N′ = ψ(v)β(N − (v/V)Y).
For |v| < V and any ψ: (i) the six components of `prime ψ V v X Y Z L M N` at every point q of k are those six
lines, with X, …, N referred to k; (ii) for six differentiable fields satisfying the Maxwell–Hertz equations in K and
both divergence equations, these fields of k satisfy the six equations of the third display, in ξ, η, ζ, τ: the
demand is met for every ψ. (The print's inference that the fields of k must be these up to ψ(v) is a premise: header.) -/
def Eq908Primed : Prop :=
  ∀ (V v ψ : ℝ) (X Y Z L M N : Pt → ℝ), |v| < V →
    (∀ q : Pt,
      prime ψ V v X Y Z L M N q 0 = ψ * ink V v X q
      ∧ prime ψ V v X Y Z L M N q 3 = ψ * ink V v L q
      ∧ prime ψ V v X Y Z L M N q 1 = ψ * beta V v * (ink V v Y q - v / V * ink V v N q)
      ∧ prime ψ V v X Y Z L M N q 4 = ψ * beta V v * (ink V v M q + v / V * ink V v Z q)
      ∧ prime ψ V v X Y Z L M N q 2 = ψ * beta V v * (ink V v Z q + v / V * ink V v M q)
      ∧ prime ψ V v X Y Z L M N q 5 = ψ * beta V v * (ink V v N q - v / V * ink V v Y q))
    ∧ (Differentiable6 X Y Z L M N → MaxwellHertz V X Y Z L M N → DivFree X Y Z → DivFree L M N →
        MaxwellHertz6 V (prime ψ V v X Y Z L M N))

/-- p. 909, first display, ψ(v)·ψ(−v) = 1 (printed φ): "Bildet man nun die Umkehrung dieses Gleichungssystems, erstens
durch Auflösen der soeben erhaltenen Gleichungen, zweitens durch Anwendung der Gleichungen auf die inverse
Transformation (von k auf K), welche durch die Geschwindigkeit −v charakterisiert ist, so folgt, indem man
berücksichtigt, daß die beiden so erhaltenen Gleichungssysteme identisch sein müssen". For |v| < V, ψp = ψ(v) ≠ 0 and
ψm = ψ(−v), on field values: (i) solving: the rule at v with ψp carries F to G exactly when F is the rule at −v with
1/ψp applied to G; (ii) the rule at −v with ψm after the rule at v with ψp multiplies every value by ψp·ψm;
(iii) if the two inverses, the rule at −v with 1/ψp and the rule at −v with ψm, are identical (a premise), then
ψp·ψm = 1. -/
def Eq909Inverse : Prop :=
  ∀ (V v ψp ψm : ℝ), |v| < V → ψp ≠ 0 →
    (∀ F G : Fin 6 → ℝ, fieldT ψp V v F = G ↔ F = fieldT (1 / ψp) V (-v) G)
    ∧ (∀ F : Fin 6 → ℝ, fieldT ψm V (-v) (fieldT ψp V v F) = fun i => ψp * ψm * F i)
    ∧ ((∀ G : Fin 6 → ℝ, fieldT (1 / ψp) V (-v) G = fieldT ψm V (-v) G) → ψp * ψm = 1)

/-- p. 909, second display, ψ(v) = ψ(−v) "aus Symmetriegründen" (printed φ), with the footnote: "Ist z. B.
X = Y = Z = L = M = 0 und N ≠ 0, so ist aus Symmetriegründen klar, daß bei Zeichenwechsel von v ohne Änderung des
numerischen Wertes auch Y′ sein Vorzeichen ändern muß, ohne seinen numerischen Wert zu ändern." For |v| < V, v ≠ 0,
N ≠ 0 and ψ : ℝ → ℝ, with the field (0, 0, 0, 0, 0, N): Y′ under the rule at v is −ψ(v)β(v/V)N, under the rule at
−v it is ψ(−v)β(v/V)N, and Y′(−v) = −Y′(v) holds exactly when ψ(−v) = ψ(v). -/
def Eq909Even : Prop :=
  ∀ (V v N : ℝ) (ψ : ℝ → ℝ), |v| < V → v ≠ 0 → N ≠ 0 →
    fieldT (ψ v) V v ![0, 0, 0, 0, 0, N] 1 = -(ψ v * beta V v * (v / V) * N)
    ∧ fieldT (ψ (-v)) V (-v) ![0, 0, 0, 0, 0, N] 1 = ψ (-v) * beta V v * (v / V) * N
    ∧ (fieldT (ψ (-v)) V (-v) ![0, 0, 0, 0, 0, N] 1 = -(fieldT (ψ v) V v ![0, 0, 0, 0, 0, N] 1) ↔ ψ (-v) = ψ v)

/-- p. 909, third display, "es ist also ψ(v) = 1" (printed φ). For 0 < V and ψ : ℝ → ℝ: (i) what the two relations
give: ψ(v)ψ(−v) = 1 and ψ(v) = ψ(−v) imply ψ(v) = 1 or ψ(v) = −1 (ψ ≡ −1 satisfies both relations: `phi_neg_one`);
(ii) at v = 0 the rule of p. 908 is the scalar ψ(0) on every value; (iii) the print's conclusion under two premises
the print does not supply: if the two relations hold for every |v| < V, ψ is continuous on (−V, V) and ψ(0) = 1
(K and k at relative rest have the same fields, (ii)), then ψ(v) = 1 for every |v| < V. -/
def Eq909One : Prop :=
  ∀ (V : ℝ) (ψ : ℝ → ℝ), 0 < V →
    (∀ v : ℝ, ψ v * ψ (-v) = 1 → ψ v = ψ (-v) → ψ v = 1 ∨ ψ v = -1)
    ∧ (∀ F : Fin 6 → ℝ, fieldT (ψ 0) V 0 F = fun i => ψ 0 * F i)
    ∧ ((∀ v : ℝ, |v| < V → ψ v * ψ (-v) = 1 ∧ ψ v = ψ (-v)) → ContinuousOn ψ (Set.Ioo (-V) V) → ψ 0 = 1 →
        ∀ v : ℝ, |v| < V → ψ v = 1)

/-- p. 909, fourth display, "und unsere Gleichungen nehmen die Form an": X′ = X, L′ = L, Y′ = β(Y − (v/V)N),
M′ = β(M + (v/V)Z), Z′ = β(Z + (v/V)M), N′ = β(N − (v/V)Y). For |v| < V: (i) the six components of
`prime 1 V v X Y Z L M N` at every point q of k are those six lines, with X, …, N referred to k; (ii) for six
differentiable fields satisfying the Maxwell–Hertz equations in K and both divergence equations, these fields of k
satisfy the Maxwell–Hertz equations in ξ, η, ζ, τ. -/
def Eq909Final : Prop :=
  ∀ (V v : ℝ) (X Y Z L M N : Pt → ℝ), |v| < V →
    (∀ q : Pt,
      prime 1 V v X Y Z L M N q 0 = ink V v X q
      ∧ prime 1 V v X Y Z L M N q 3 = ink V v L q
      ∧ prime 1 V v X Y Z L M N q 1 = beta V v * (ink V v Y q - v / V * ink V v N q)
      ∧ prime 1 V v X Y Z L M N q 4 = beta V v * (ink V v M q + v / V * ink V v Z q)
      ∧ prime 1 V v X Y Z L M N q 2 = beta V v * (ink V v Z q + v / V * ink V v M q)
      ∧ prime 1 V v X Y Z L M N q 5 = beta V v * (ink V v N q - v / V * ink V v Y q))
    ∧ (Differentiable6 X Y Z L M N → MaxwellHertz V X Y Z L M N → DivFree X Y Z → DivFree L M N →
        MaxwellHertz6 V (prime 1 V v X Y Z L M N))

end Einstein1905.Elektrodynamik
