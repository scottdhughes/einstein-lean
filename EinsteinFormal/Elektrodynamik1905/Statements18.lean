import EinsteinFormal.Elektrodynamik1905.Defs18

/-!
# Statements: § 9 of *Zur Elektrodynamik bewegter Körper* (1905), pp. 916–917

Same layout as legs 12–17 (`EinsteinFormal.Elektrodynamik1905.Statements17`): each statement is a `Prop`, proved in
`EinsteinFormal.Elektrodynamik1905.Proofs18`. Page: p. 916, every display of § 9, 17 rows: the Maxwell–Hertz equations
with the convection current for K (rows 1–6), ρ (row 7), the transformed system (rows 8–13), u_ξ, u_η, u_ζ (rows 14–16)
and ρ′ (row 17). Three claims of the closing prose (p. 917) are stated with them: that (u_ξ, u_η, u_ζ) is "die
Geschwindigkeit der elektrischen Massen im System k gemessen", "wie aus dem Additionstheorem der Geschwindigkeiten (§ 5)
folgt"; that with it "die elektrodynamische Grundlage der Lorentzschen Theorie der Elektrodynamik bewegter Körper dem
Relativitätsprinzip entspricht"; and the charge theorem, "Bewegt sich ein elektrisch geladener Körper beliebig im Raume
und ändert sich hierbei seine Ladung nicht, von einem mit dem Körper bewegten Koordinatensystem aus betrachtet, so
bleibt seine Ladung auch — von dem 'ruhenden' System K aus betrachtet — konstant" ("leicht gefolgert"; the print gives
no derivation).

**The equations and ρ.** The six rows of p. 916 are `MaxwellLorentz V u X Y Z L M N`, with the velocity of the
electricity a field u on the events of K ("(u_x, u_y, u_z) den Geschwindigkeitsvektor der Elektrizität") and ρ = ∂X/∂x +
∂Y/∂y + ∂Z/∂z by definition (`rho`): "wobei ρ = … die 4π-fache Dichte der Elektrizität … bedeutet" introduces ρ by its
formula, so the density is defined by the divergence of the electric force (Gauss's law as a definition, a reading).
With ρ = 0 the six rows are § 6's `MaxwellHertz`, whatever u (`maxwellLorentz_of_divFree`).

**The transformation.** "Diese Gleichungen … transformieren wir": the chain rule of § 6 (`Eq907Chain`, leg 15) and
the fields of k of p. 909, `prime 1 V v X Y Z L M N`, whose components X′, …, N′ are X, β(Y − (v/V)N),
β(Z + (v/V)M), L, β(M + (v/V)Z), β(N − (v/V)Y) referred to k (`Eq909Final`). Row 17 first: ρ′ = ∂X′/∂ξ + ∂Y′/∂η +
∂Z′/∂ζ (by definition, `rho6`) equals β(1 − v u_x/V²) ρ + (βv/V)·(the X row of K), so the printed value holds
wherever the X row holds (`Eq916Rho`; the mirror). Then the six rows of the transformed system, each at the point
q of k with X, …, N, u and ρ at the point `lorentz V (−v) q` of K: the X′ row is the X row of K divided by
β(1 − u_x v/V²) once ρ′ is replaced by its value (u_ξ ρ′ = β(u_x − v) ρ needs the cancellation of 1 − u_x v/V²);
the L′ row is β·(the L row) + (βv/V)·(∂L/∂x + ∂M/∂y + ∂N/∂z); the Y′ and Z′ rows are their own rows of K plus a
multiple of the X row (through ρ′: u_η ρ′ = u_y ρ + (u_y v/(V(1 − u_x v/V²)))·(the X row)); the M′ and N′ rows are
their own rows of K (`Eq916Transformed`). So the convection current enters the three electric rows through ρ′ only,
and the system has the form of the K-system with (u_ξ, u_η, u_ζ) for (u_x, u_y, u_z): `MaxwellLorentz6 V (uk V v u)
(prime 1 V v X Y Z L M N)` (`Eq917Relativity`), "dem Relativitätsprinzip entspricht".

**The factor 1/V of the magnetic rows (a misprint).** The print's rows 9, 11, 13 read ∂L′/∂τ = ∂Y′/∂ζ − ∂Z′/∂η, ∂M′/∂τ =
…, ∂N′/∂τ = … without the factor 1/V that rows 2, 4, 6 of K and the system of § 6 (p. 908) carry. The rows with 1/V are
combinations of the K-rows and ∂L/∂x + ∂M/∂y + ∂N/∂z = 0; the rows as printed are not (the mirror), and the printed M′
row fails at v = 0 for the plane wave of p. 910 with V = 2 (`printed_magnetic_rows_false`). The statements carry the
1/V; the printed form is a control that fails.

**The magnetic divergence, a tacit premise (as in leg 15).** The L′ row needs ∂L/∂x + ∂M/∂y + ∂N/∂z = 0 (`DivFree L M
N`), which the six rows of p. 916 do not imply (L = x, the other fields 0, u = 0 satisfies them with ∂L/∂x = 1:
`rows_not_divH`) and without which the L′ row fails (`transformed_needs_divH`): it is part of the Maxwell–Hertz
equations (no magnetic poles) and is a hypothesis wherever the transformed system is asserted. The electric divergence
is now ρ and needs no premise. The k-magnetic divergence vanishes in turn, ∂L′/∂ξ + ∂M′/∂η + ∂N′/∂ζ = β(∂L/∂x + ∂M/∂y +
∂N/∂z) + (βv/V)·(the L row) (`Eq917Relativity`, second part).

**The velocity (rows 14–16) and § 5.** u_ξ, u_η, u_ζ are `uxi`, `ueta`, `uzeta` as printed; `uk V v u` is the
field (u_ξ, u_η, u_ζ) on the points of k, formed from u at the corresponding point of K. "Wie aus dem
Additionstheorem der Geschwindigkeiten (§ 5) folgt": u_ξ is leg 13's `addVel V (−v) u_x`, the collinear law of
p. 906 with −v, and the point moving uniformly in K through the origin, (u_x t, u_y t, u_z t, t), has the k-image
(u_ξ τ, u_η τ, u_ζ τ, τ) with τ = β(1 − v u_x/V²) t, so (u_ξ, u_η, u_ζ) is its velocity measured in k
(`Eq916Velocity`). The fractions need 1 − u_x v/V² ≠ 0 (|u_x| < V gives it; the print has no hypothesis, as on
p. 905): it is a hypothesis wherever u_ξ, u_η, u_ζ occur in an equation.

**The charge theorem (p. 917), a reading.** Read for a body at rest in k (the moving system "mit dem Körper bewegt"; the
print's "beliebig im Raume", arbitrary motion, is not formalized) that fills the region B of k with the density ρ₀/4π
independent of τ ("ändert sich hierbei seine Ladung nicht"). From K the body occupies at the time t the region `regionK
V v B t`, the preimage of B under (x, y, z) ↦ (β(x − vt), y, z) (`kSpace`); its volume is √(1 − (v/V)²) times that of B
(the map is linear with determinant β after a translation: as leg 17's ellipsoid); its density in K is βρ₀ at the
corresponding point (row 17 with u_x = v: ρ′ = β(1 − (v/V)²) ρ = ρ/β, `Eq916Rho`, third part); and its charge in K, the
integral of the K-density over the K-region divided by 4π (`chargeIn`), equals its charge in k at every time t:
`Eq917Charge`, as a change of variables for the integral (with ρ₀ measurable and B a measurable set), and then for the
fields themselves: if u_x = v at every event (the electricity moves with k along x; u_y and u_z are not restricted, so
the statement is stronger than the reading) and ρ′ of the fields of k is ρ₀ at the point of k, the charge computed from
ρ = `rho X Y Z` over `regionK` is `chargeIn ρ₀ B` for every t. The uniform-density case, (βρ₀/4π)(S/β) = ρ₀S/4π, is
`charge_uniform`. Conservation in K itself, ∂ρ/∂t + ∂(u_x ρ)/∂x + ∂(u_y ρ)/∂y + ∂(u_z ρ)/∂z = 0 for twice differentiable
fields, follows from the three electric rows and Schwarz (`continuity`; unprinted).

**Hypotheses.** |v| < V wherever the transformation occurs (0 < V follows); `Differentiable6` wherever a field is
differentiated after the transformation; `MaxwellLorentz` and `DivFree L M N` wherever the transformed system or the
k-system is asserted; 1 − u_x v/V² ≠ 0 at every event wherever u_ξ, u_η, u_ζ enter an equation (in `Eq916Transformed`
only the X′, Y′, Z′ rows use it; the three magnetic rows hold without it); `MeasurableSet B` and `Measurable ρ₀` for the
integrals. Lean's x/0 = 0, `Real.sqrt` of a negative number = 0, the Bochner integral's value 0 for a non-integrable
function and `ENNReal.ofReal` never enter the statements under these hypotheses except where noted (`chargeIn` of a
non-integrable density is 0 on both sides of `Eq917Charge`).

**Not formalized.** The Lorentz theory as "die elektromagnetische Grundlage der Lorentzschen Elektrodynamik und
Optik bewegter Körper" ("die elektrischen Massen unveränderlich an kleine starre Körper (Ionen, Elektronen)
gebunden"); the relativity principle as a principle (what is proved is that the transformed system has the form of
the K-system); the velocity of the electricity for a non-uniform motion (the velocity transformation is stated for
uniform motion through the origin, as § 5 states it); the charge theorem for a body moving "beliebig im Raume"
(above); § 10.

**Further named lemmas** (proved in `Proofs18`): `maxwellLorentz_of_divFree`, `rows_not_divH`, `transformed_needs_divH`,
`printed_magnetic_rows_false`, `maxwellLorentz_satisfiable` (the hypotheses of the leg are consistent with ρ ≠ 0: X = x,
N = (v/V) y, the other four fields 0, u = (v, 0, 0) satisfies the six rows with ρ = 1 and ∂L/∂x + ∂M/∂y + ∂N/∂z = 0, and
ρ′ = 1/β), `uk_inverse` (the rule of rows 14–16 at −v undoes the rule at v), `transformed_converse18` ("entspricht" read
two-way: the K-system from the k-system), `charge_uniform`, `continuity`, and helpers.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 916, rows 1–7: `MaxwellLorentz V u X Y Z L M N` is the six printed rows at every point,
(1/V){u_x ρ + ∂X/∂t} = ∂N/∂y − ∂M/∂z, (1/V) ∂L/∂t = ∂Y/∂z − ∂Z/∂y, (1/V){u_y ρ + ∂Y/∂t} = ∂L/∂z − ∂N/∂x,
(1/V) ∂M/∂t = ∂Z/∂x − ∂X/∂z, (1/V){u_z ρ + ∂Z/∂t} = ∂M/∂x − ∂L/∂y, (1/V) ∂N/∂t = ∂X/∂y − ∂Y/∂x, with
ρ = ∂X/∂x + ∂Y/∂y + ∂Z/∂z (row 7, `rho`), both displayed (the predicate and the definition unfolded). -/
def Eq916Maxwell : Prop :=
  ∀ (V : ℝ) (u : Pt → Fin 3 → ℝ) (X Y Z L M N : Pt → ℝ),
    (MaxwellLorentz V u X Y Z L M N ↔ ∀ p : Pt,
      1 / V * (u p 0 * rho X Y Z p + pd X 3 p) = pd N 1 p - pd M 2 p
      ∧ 1 / V * pd L 3 p = pd Y 2 p - pd Z 1 p
      ∧ 1 / V * (u p 1 * rho X Y Z p + pd Y 3 p) = pd L 2 p - pd N 0 p
      ∧ 1 / V * pd M 3 p = pd Z 0 p - pd X 2 p
      ∧ 1 / V * (u p 2 * rho X Y Z p + pd Z 3 p) = pd M 0 p - pd L 1 p
      ∧ 1 / V * pd N 3 p = pd X 1 p - pd Y 0 p)
    ∧ ∀ p : Pt, rho X Y Z p = pd X 0 p + pd Y 1 p + pd Z 2 p

/-- p. 916, rows 14–16, and p. 917, "der Vektor (u_ξ, u_η, u_ζ) nichts anderes ist als die Geschwindigkeit der
elektrischen Massen im System k gemessen", "wie aus dem Additionstheorem der Geschwindigkeiten (§ 5) folgt":
u_ξ = (u_x − v)/(1 − u_x v/V²), u_η = u_y/(β(1 − u_x v/V²)), u_ζ = u_z/(β(1 − u_x v/V²)) (`uxi`, `ueta`, `uzeta`,
displayed), and the field (u_ξ, u_η, u_ζ) on k is these three at the corresponding point of K (`uk`, displayed);
u_ξ is § 5's `addVel V (−v) u_x`, the collinear law with −v; and for |v| < V and 1 − u_x v/V² ≠ 0, the point moving
uniformly in K, (u_x t, u_y t, u_z t, t), has the k-image (u_ξ τ, u_η τ, u_ζ τ, τ) with τ = β(1 − v u_x/V²) t for
every t: (u_ξ, u_η, u_ζ) is its velocity measured in k. -/
def Eq916Velocity : Prop :=
  ∀ (V v ux uy uz : ℝ) (u : Pt → Fin 3 → ℝ) (q : Pt),
    uxi V v ux = (ux - v) / (1 - ux * v / V ^ 2)
    ∧ ueta V v ux uy = uy / (beta V v * (1 - ux * v / V ^ 2))
    ∧ uzeta V v ux uz = uz / (beta V v * (1 - ux * v / V ^ 2))
    ∧ uk V v u q = ![uxi V v (u (lorentz V (-v) q) 0),
        ueta V v (u (lorentz V (-v) q) 0) (u (lorentz V (-v) q) 1),
        uzeta V v (u (lorentz V (-v) q) 0) (u (lorentz V (-v) q) 2)]
    ∧ uxi V v ux = addVel V (-v) ux
    ∧ (|v| < V → 1 - ux * v / V ^ 2 ≠ 0 → ∀ t : ℝ,
        lorentz V v (ev (ux * t) (uy * t) (uz * t) t)
          = ev (uxi V v ux * (beta V v * (1 - v * ux / V ^ 2) * t))
              (ueta V v ux uy * (beta V v * (1 - v * ux / V ^ 2) * t))
              (uzeta V v ux uz * (beta V v * (1 - v * ux / V ^ 2) * t))
              (beta V v * (1 - v * ux / V ^ 2) * t))

/-- p. 916, row 17: ρ′ = ∂X′/∂ξ + ∂Y′/∂η + ∂Z′/∂ζ = β(1 − v u_x/V²) ρ. For |v| < V, six differentiable fields and the
six rows of p. 916 in K: at every point q of k, with X′, Y′, Z′ the first three components of
`prime 1 V v X Y Z L M N` and p = `lorentz V (−v) q` the corresponding point of K, ρ′ := `rho6` of the fields of k
is ∂X′/∂ξ + ∂Y′/∂η + ∂Z′/∂ζ (by definition, displayed) and equals β(1 − v u_x(p)/V²) ρ(p); and where the
electricity moves with k, u_x(p) = v, ρ(p) = β ρ′(q) (the density of a body at rest in k, seen from K; for the
charge theorem). Only the X row of K is used. -/
def Eq916Rho : Prop :=
  ∀ (V v : ℝ) (u : Pt → Fin 3 → ℝ) (X Y Z L M N : Pt → ℝ), |v| < V → Differentiable6 X Y Z L M N →
    MaxwellLorentz V u X Y Z L M N → ∀ q : Pt,
      rho6 (prime 1 V v X Y Z L M N) q
        = pd (fun r => prime 1 V v X Y Z L M N r 0) 0 q + pd (fun r => prime 1 V v X Y Z L M N r 1) 1 q
          + pd (fun r => prime 1 V v X Y Z L M N r 2) 2 q
      ∧ rho6 (prime 1 V v X Y Z L M N) q
        = beta V v * (1 - v * u (lorentz V (-v) q) 0 / V ^ 2) * rho X Y Z (lorentz V (-v) q)
      ∧ (u (lorentz V (-v) q) 0 = v →
          rho X Y Z (lorentz V (-v) q) = beta V v * rho6 (prime 1 V v X Y Z L M N) q)

/-- p. 916, rows 8–13, the transformed system, with the factor 1/V in the three magnetic rows (the printed rows
lack it: the header). For |v| < V, six differentiable fields satisfying the six rows of p. 916 in K and
∂L/∂x + ∂M/∂y + ∂N/∂z = 0, and 1 − u_x v/V² ≠ 0 at every event: at every point q of k, with X′, …, N′ the
components of `prime 1 V v X Y Z L M N`, ρ′ = `rho6` of them and (u_ξ, u_η, u_ζ) = `uk V v u q`:
(1/V){u_ξ ρ′ + ∂X′/∂τ} = ∂N′/∂η − ∂M′/∂ζ, (1/V) ∂L′/∂τ = ∂Y′/∂ζ − ∂Z′/∂η, (1/V){u_η ρ′ + ∂Y′/∂τ} = ∂L′/∂ζ − ∂N′/∂ξ,
(1/V) ∂M′/∂τ = ∂Z′/∂ξ − ∂X′/∂ζ, (1/V){u_ζ ρ′ + ∂Z′/∂τ} = ∂M′/∂ξ − ∂L′/∂η, (1/V) ∂N′/∂τ = ∂X′/∂η − ∂Y′/∂ξ. -/
def Eq916Transformed : Prop :=
  ∀ (V v : ℝ) (u : Pt → Fin 3 → ℝ) (X Y Z L M N : Pt → ℝ), |v| < V → Differentiable6 X Y Z L M N →
    MaxwellLorentz V u X Y Z L M N → DivFree L M N → (∀ p : Pt, 1 - u p 0 * v / V ^ 2 ≠ 0) →
    ∀ q : Pt,
      1 / V * (uk V v u q 0 * rho6 (prime 1 V v X Y Z L M N) q
          + pd (fun r => prime 1 V v X Y Z L M N r 0) 3 q)
        = pd (fun r => prime 1 V v X Y Z L M N r 5) 1 q - pd (fun r => prime 1 V v X Y Z L M N r 4) 2 q
      ∧ 1 / V * pd (fun r => prime 1 V v X Y Z L M N r 3) 3 q
        = pd (fun r => prime 1 V v X Y Z L M N r 1) 2 q - pd (fun r => prime 1 V v X Y Z L M N r 2) 1 q
      ∧ 1 / V * (uk V v u q 1 * rho6 (prime 1 V v X Y Z L M N) q
          + pd (fun r => prime 1 V v X Y Z L M N r 1) 3 q)
        = pd (fun r => prime 1 V v X Y Z L M N r 3) 2 q - pd (fun r => prime 1 V v X Y Z L M N r 5) 0 q
      ∧ 1 / V * pd (fun r => prime 1 V v X Y Z L M N r 4) 3 q
        = pd (fun r => prime 1 V v X Y Z L M N r 2) 0 q - pd (fun r => prime 1 V v X Y Z L M N r 0) 2 q
      ∧ 1 / V * (uk V v u q 2 * rho6 (prime 1 V v X Y Z L M N) q
          + pd (fun r => prime 1 V v X Y Z L M N r 2) 3 q)
        = pd (fun r => prime 1 V v X Y Z L M N r 4) 0 q - pd (fun r => prime 1 V v X Y Z L M N r 3) 1 q
      ∧ 1 / V * pd (fun r => prime 1 V v X Y Z L M N r 5) 3 q
        = pd (fun r => prime 1 V v X Y Z L M N r 0) 1 q - pd (fun r => prime 1 V v X Y Z L M N r 1) 0 q

/-- p. 917, "so ist damit gezeigt, daß … die elektrodynamische Grundlage der Lorentzschen Theorie der Elektrodynamik
bewegter Körper dem Relativitätsprinzip entspricht": for |v| < V, six differentiable fields satisfying the six rows
of p. 916 in K and ∂L/∂x + ∂M/∂y + ∂N/∂z = 0: (i) if 1 − u_x v/V² ≠ 0 at every event, the fields of k with the
velocity (u_ξ, u_η, u_ζ) satisfy the same six equations in ξ, η, ζ, τ (the system of p. 916 has the same form in k);
(ii) the magnetic fields of k are divergence-free in k, ∂L′/∂ξ + ∂M′/∂η + ∂N′/∂ζ = 0 (the tacit premise is
reproduced in k). -/
def Eq917Relativity : Prop :=
  ∀ (V v : ℝ) (u : Pt → Fin 3 → ℝ) (X Y Z L M N : Pt → ℝ), |v| < V → Differentiable6 X Y Z L M N →
    MaxwellLorentz V u X Y Z L M N → DivFree L M N →
    ((∀ p : Pt, 1 - u p 0 * v / V ^ 2 ≠ 0) → MaxwellLorentz6 V (uk V v u) (prime 1 V v X Y Z L M N))
    ∧ DivFree (fun q => prime 1 V v X Y Z L M N q 3) (fun q => prime 1 V v X Y Z L M N q 4)
        (fun q => prime 1 V v X Y Z L M N q 5)

/-- p. 917, the charge theorem, read for a body at rest in k (the header). For |v| < V: (i) the point of k at which
the event (x, y, z, t) of K lies is (β(x − vt), y, z) (`kSpace`, displayed); (ii) for every region B of k and every
time t of K, the volume of the region of K occupied by a body at rest in k filling B is √(1 − (v/V)²) times the
volume of B; (iii) for a measurable density ρ₀ on a measurable region B of k, the charge of the body with the
K-density βρ₀ at the corresponding point of k (row 17 with u_x = v), integrated over the K-region at the time t,
is the charge ρ₀ integrated over B: the charge is the same in K at every time t ("bleibt seine Ladung … konstant");
(iv) the same for the fields: if six differentiable fields satisfy the six rows of p. 916 in K with the electricity
moving with k along x (u_x = v at every event; u_y, u_z unrestricted) and ρ′ of the fields of k is ρ₀ at the point
of k, then the charge computed
from ρ = ∂X/∂x + ∂Y/∂y + ∂Z/∂z over the K-region at the time t is `chargeIn ρ₀ B` for every t. -/
def Eq917Charge : Prop :=
  ∀ (V v : ℝ), |v| < V →
    (∀ (t : ℝ) (w : Fin 3 → ℝ), kSpace V v t w = ![beta V v * (w 0 - v * t), w 1, w 2])
    ∧ (∀ (B : Set (Fin 3 → ℝ)) (t : ℝ),
        MeasureTheory.volume (regionK V v B t)
          = ENNReal.ofReal (Real.sqrt (1 - (v / V) ^ 2)) * MeasureTheory.volume B)
    ∧ (∀ (B : Set (Fin 3 → ℝ)) (ρ₀ : (Fin 3 → ℝ) → ℝ) (t : ℝ), MeasurableSet B → Measurable ρ₀ →
        chargeIn (fun w => beta V v * ρ₀ (kSpace V v t w)) (regionK V v B t) = chargeIn ρ₀ B)
    ∧ (∀ (u : Pt → Fin 3 → ℝ) (X Y Z L M N : Pt → ℝ) (ρ₀ : (Fin 3 → ℝ) → ℝ) (B : Set (Fin 3 → ℝ)) (t : ℝ),
        Differentiable6 X Y Z L M N → MaxwellLorentz V u X Y Z L M N → (∀ p : Pt, u p 0 = v) →
        (∀ q : Pt, rho6 (prime 1 V v X Y Z L M N) q = ρ₀ ![q 0, q 1, q 2]) →
        MeasurableSet B → Measurable ρ₀ →
        chargeIn (fun w => rho X Y Z (ev (w 0) (w 1) (w 2) t)) (regionK V v B t) = chargeIn ρ₀ B)

end Einstein1905.Elektrodynamik
