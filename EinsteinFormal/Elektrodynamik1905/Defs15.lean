import EinsteinFormal.Elektrodynamik1905.Defs12

/-!
# Definitions for § 6 of *Zur Elektrodynamik bewegter Körper* (1905)

A. Einstein, Annalen der Physik 17 (1905), 891–921, § 6 (pp. 907–910): "Transformation der Maxwell-Hertzschen
Gleichungen für den leeren Raum". Displays as printed (pp. 907–909).

Coordinates as in legs 12–14: a point of K is `Pt = Fin 4 → ℝ` with index 0 = x, 1 = y, 2 = z, 3 = t, the time last; a
point of k likewise, 0 = ξ, 1 = η, 2 = ζ, 3 = τ; `pd F c p` is ∂F/∂p_c (leg 1); the transformation of § 3 is `lorentz V
v` of leg 12, (x, y, z, t) ↦ (β(x − vt), y, z, β(t − vx/V²)), whose inverse is `lorentz V (−v)` (`Eq902Final`, last
conjunct). The fields "(X, Y, Z) den Vektor der elektrischen, (L, M, N) den der magnetischen Kraft" are six functions
`Pt → ℝ` of the point of K. Field values at one point are `Fin 6 → ℝ` in the order X, Y, Z, L, M, N (indices 0–5). `V`
is the speed of light and `v` the velocity of k, with |v| < V wherever a statement needs it.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 907, first display: "Die Maxwell-Hertzschen Gleichungen für den leeren Raum mögen gültig sein für das ruhende
System K", the six printed rows at every point, in the print's row order (X, L; Y, M; Z, N):
(1/V) ∂X/∂t = ∂N/∂y − ∂M/∂z, (1/V) ∂L/∂t = ∂Y/∂z − ∂Z/∂y, (1/V) ∂Y/∂t = ∂L/∂z − ∂N/∂x,
(1/V) ∂M/∂t = ∂Z/∂x − ∂X/∂z, (1/V) ∂Z/∂t = ∂M/∂x − ∂L/∂y, (1/V) ∂N/∂t = ∂X/∂y − ∂Y/∂x. -/
def MaxwellHertz (V : ℝ) (X Y Z L M N : Pt → ℝ) : Prop :=
  ∀ p : Pt,
    1 / V * pd X 3 p = pd N 1 p - pd M 2 p ∧ 1 / V * pd L 3 p = pd Y 2 p - pd Z 1 p
    ∧ 1 / V * pd Y 3 p = pd L 2 p - pd N 0 p ∧ 1 / V * pd M 3 p = pd Z 0 p - pd X 2 p
    ∧ 1 / V * pd Z 3 p = pd M 0 p - pd L 1 p ∧ 1 / V * pd N 3 p = pd X 1 p - pd Y 0 p

/-- The divergence equation ∂A/∂x + ∂B/∂y + ∂C/∂z = 0 at every point, for (A, B, C) = (X, Y, Z) or (L, M, N). The
print does not write these two equations; they are part of "für den leeren Raum" (no charge, no magnetic poles)
and are needed for the X and L rows of the transformed system (`Statements15`, header). -/
def DivFree (A B C : Pt → ℝ) : Prop := ∀ p : Pt, pd A 0 p + pd B 1 p + pd C 2 p = 0

/-- The six fields are differentiable (the print's fields are smooth; the chain rule needs this much). -/
def Differentiable6 (X Y Z L M N : Pt → ℝ) : Prop :=
  Differentiable ℝ X ∧ Differentiable ℝ Y ∧ Differentiable ℝ Z
    ∧ Differentiable ℝ L ∧ Differentiable ℝ M ∧ Differentiable ℝ N

/-- p. 907, "indem wir die elektromagnetischen Vorgänge auf das dort eingeführte, mit der Geschwindigkeit v bewegte
Koordinatensystem beziehen": a field F of K referred to k is its value at the point of K whose image under the
transformation of § 3 is the point q of k, `F (lorentz V (−v) q)`. So the print's ∂X/∂τ is `pd (ink V v X) 3` and its
∂X/∂ξ is `pd (ink V v X) 0`. -/
noncomputable def ink (V v : ℝ) (F : Pt → ℝ) (q : Pt) : ℝ := F (lorentz V (-v) q)

/-- p. 908, fourth display, on field values: (X, Y, Z, L, M, N) ↦ (X′, Y′, Z′, L′, M′, N′) with X′ = ψ(v)X,
Y′ = ψ(v)β(Y − (v/V)N), Z′ = ψ(v)β(Z + (v/V)M), L′ = ψ(v)L, M′ = ψ(v)β(M + (v/V)Z), N′ = ψ(v)β(N − (v/V)Y), for the
real parameter ψ (= ψ(v)) and β = `beta V v`. Indices 0–5 are X, Y, Z, L, M, N. -/
noncomputable def fieldT (ψ V v : ℝ) (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![ψ * F 0, ψ * beta V v * (F 1 - v / V * F 5), ψ * beta V v * (F 2 + v / V * F 4),
    ψ * F 3, ψ * beta V v * (F 4 + v / V * F 2), ψ * beta V v * (F 5 - v / V * F 1)]

/-- The six fields at the point p of K, as one value `Fin 6 → ℝ`. -/
def vals (X Y Z L M N : Pt → ℝ) (p : Pt) : Fin 6 → ℝ := ![X p, Y p, Z p, L p, M p, N p]

/-- The six fields of k, as functions of the point q of k, built from the six fields E of K (as one function
`Pt → Fin 6 → ℝ`) by the rule of p. 908 applied to their values at the point of K whose image is q. -/
noncomputable def prime6 (ψ V v : ℝ) (E : Pt → Fin 6 → ℝ) (q : Pt) : Fin 6 → ℝ :=
  fieldT ψ V v (E (lorentz V (-v) q))

/-- p. 908, fourth display, as functions of the point of k: (X′, Y′, Z′, L′, M′, N′) = `prime ψ V v X Y Z L M N`,
with X, …, N referred to k (`ink`). -/
noncomputable def prime (ψ V v : ℝ) (X Y Z L M N : Pt → ℝ) : Pt → Fin 6 → ℝ :=
  prime6 ψ V v (vals X Y Z L M N)

/-- p. 908, third display: the Maxwell–Hertz equations for six fields given as one function `Pt → Fin 6 → ℝ` of the
point of k; the printed rows in ξ, η, ζ, τ for X′, …, N′ are `MaxwellHertz` in indices 0–3 of the point of k. -/
def MaxwellHertz6 (V : ℝ) (E : Pt → Fin 6 → ℝ) : Prop :=
  MaxwellHertz V (fun q => E q 0) (fun q => E q 1) (fun q => E q 2)
    (fun q => E q 3) (fun q => E q 4) (fun q => E q 5)

/-- Both divergence equations for six fields given as one function. -/
def DivFree6 (E : Pt → Fin 6 → ℝ) : Prop :=
  DivFree (fun q => E q 0) (fun q => E q 1) (fun q => E q 2)
    ∧ DivFree (fun q => E q 3) (fun q => E q 4) (fun q => E q 5)

end Einstein1905.Elektrodynamik
