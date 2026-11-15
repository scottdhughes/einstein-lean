import EinsteinFormal.Elektrodynamik1905.Defs13
import EinsteinFormal.Elektrodynamik1905.Defs16

/-!
# Definitions for § 9 of *Zur Elektrodynamik bewegter Körper* (1905)

A. Einstein, Annalen der Physik 17 (1905), 891–921, § 9 (pp. 916–917): "Transformation der Maxwell-Hertzschen
Gleichungen mit Berücksichtigung der Konvektionsströme". Displays as printed (p. 916, 17 rows; p. 917 carries only the
closing prose of § 9).

Coordinates as in legs 12–17: a point (event) of K is `Pt = Fin 4 → ℝ` with index 0 = x, 1 = y, 2 = z, 3 = t, the time
last; a point of k likewise, 0 = ξ, 1 = η, 2 = ζ, 3 = τ; `pd F c p` is ∂F/∂p_c (leg 1); the transformation of § 3 is
`lorentz V v` of leg 12, with inverse `lorentz V (−v)`. The six fields and their transformation are leg 15's layer
(`MaxwellHertz`, `DivFree`, `Differentiable6`, `ink`, `fieldT`, `vals`, `prime6`, `prime`, `MaxwellHertz6`, `DivFree6`):
the fields of k are `prime 1 V v X Y Z L M N`, with the components X′, Y′, Z′, L′, M′, N′ (indices 0–5) as functions of
the point q of k, the final fields of p. 909. New here: the velocity of the electricity, a field `u : Pt → Fin 3 → ℝ` on
the events of K (index 0 = u_x, 1 = u_y, 2 = u_z), and its counterpart in k. A region of space at one time is a `Set
(Fin 3 → ℝ)` (index 0 = x or ξ, 1 = y or η, 2 = z or ζ), its volume Lebesgue measure `MeasureTheory.volume`, as in
leg 17. `V` is the speed of light, `v` the velocity of k, |v| < V wherever a statement needs it.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 916, row 7: ρ = ∂X/∂x + ∂Y/∂y + ∂Z/∂z, "wobei ρ = … die 4π-fache Dichte der Elektrizität … bedeutet": the
print introduces ρ by this formula, so it is a definition (the divergence of the electric force). -/
noncomputable def rho (X Y Z : Pt → ℝ) (p : Pt) : ℝ := pd X 0 p + pd Y 1 p + pd Z 2 p

/-- ρ for six fields given as one function `Pt → Fin 6 → ℝ`: the divergence of its first three components. For the
fields of k this is p. 916's ρ′ = ∂X′/∂ξ + ∂Y′/∂η + ∂Z′/∂ζ. -/
noncomputable def rho6 (E : Pt → Fin 6 → ℝ) (q : Pt) : ℝ :=
  rho (fun r => E r 0) (fun r => E r 1) (fun r => E r 2) q

/-- p. 916, rows 1–6, the Maxwell–Hertz equations "mit Berücksichtigung der Konvektionsströme": the six printed rows
at every point, in the print's row order (X, L; Y, M; Z, N), for the velocity field u of the electricity
(u p 0 = u_x, u p 1 = u_y, u p 2 = u_z at the event p) and ρ = `rho X Y Z`:
(1/V){u_x ρ + ∂X/∂t} = ∂N/∂y − ∂M/∂z, (1/V) ∂L/∂t = ∂Y/∂z − ∂Z/∂y, (1/V){u_y ρ + ∂Y/∂t} = ∂L/∂z − ∂N/∂x,
(1/V) ∂M/∂t = ∂Z/∂x − ∂X/∂z, (1/V){u_z ρ + ∂Z/∂t} = ∂M/∂x − ∂L/∂y, (1/V) ∂N/∂t = ∂X/∂y − ∂Y/∂x. -/
def MaxwellLorentz (V : ℝ) (u : Pt → Fin 3 → ℝ) (X Y Z L M N : Pt → ℝ) : Prop :=
  ∀ p : Pt,
    1 / V * (u p 0 * rho X Y Z p + pd X 3 p) = pd N 1 p - pd M 2 p
    ∧ 1 / V * pd L 3 p = pd Y 2 p - pd Z 1 p
    ∧ 1 / V * (u p 1 * rho X Y Z p + pd Y 3 p) = pd L 2 p - pd N 0 p
    ∧ 1 / V * pd M 3 p = pd Z 0 p - pd X 2 p
    ∧ 1 / V * (u p 2 * rho X Y Z p + pd Z 3 p) = pd M 0 p - pd L 1 p
    ∧ 1 / V * pd N 3 p = pd X 1 p - pd Y 0 p

/-- The same equations for six fields given as one function and a velocity field: for the fields of k with the
velocity of the electricity referred to k, the printed rows 8–13 in ξ, η, ζ, τ (with the factor 1/V in every row:
the header of `Statements18`). -/
def MaxwellLorentz6 (V : ℝ) (u : Pt → Fin 3 → ℝ) (E : Pt → Fin 6 → ℝ) : Prop :=
  MaxwellLorentz V u (fun q => E q 0) (fun q => E q 1) (fun q => E q 2)
    (fun q => E q 3) (fun q => E q 4) (fun q => E q 5)

/-- p. 916, row 14: u_ξ = (u_x − v)/(1 − u_x v/V²). -/
noncomputable def uxi (V v ux : ℝ) : ℝ := (ux - v) / (1 - ux * v / V ^ 2)

/-- p. 916, row 15: u_η = u_y/(β(1 − u_x v/V²)). -/
noncomputable def ueta (V v ux uy : ℝ) : ℝ := uy / (beta V v * (1 - ux * v / V ^ 2))

/-- p. 916, row 16: u_ζ = u_z/(β(1 − u_x v/V²)). -/
noncomputable def uzeta (V v ux uz : ℝ) : ℝ := uz / (beta V v * (1 - ux * v / V ^ 2))

/-- The velocity of the electricity referred to k: at the point q of k, the vector (u_ξ, u_η, u_ζ) of rows 14–16
formed from the value of u at the point of K whose image is q (p. 917: "der Vektor (u_ξ, u_η, u_ζ) … die
Geschwindigkeit der elektrischen Massen im System k gemessen"). -/
noncomputable def uk (V v : ℝ) (u : Pt → Fin 3 → ℝ) (q : Pt) : Fin 3 → ℝ :=
  ![uxi V v (u (lorentz V (-v) q) 0),
    ueta V v (u (lorentz V (-v) q) 0) (u (lorentz V (-v) q) 1),
    uzeta V v (u (lorentz V (-v) q) 0) (u (lorentz V (-v) q) 2)]

/-- The point (ξ, η, ζ) of k at which the event (x, y, z, t) of K lies: the space part of its image under the
transformation of § 3 (for the charge theorem of p. 917). -/
noncomputable def kSpace (V v t : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![lorentz V v (ev (w 0) (w 1) (w 2) t) 0, lorentz V v (ev (w 0) (w 1) (w 2) t) 1,
    lorentz V v (ev (w 0) (w 1) (w 2) t) 2]

/-- p. 917, "von einem mit dem Körper bewegten Koordinatensystem aus betrachtet": a body at rest in k that fills the
region B of k occupies, at the time t of K, the region of K whose points lie at points of B, the preimage of B under
`kSpace V v t` (as leg 13's sphere at rest in k, seen from K at t = 0). -/
noncomputable def regionK (V v : ℝ) (B : Set (Fin 3 → ℝ)) (t : ℝ) : Set (Fin 3 → ℝ) :=
  kSpace V v t ⁻¹' B

/-- The charge of a body of density ρ/4π filling the region S ("ρ die 4π-fache Dichte der Elektrizität"): the
integral of ρ over S divided by 4π (Lebesgue measure; the Bochner integral, which is 0 when ρ is not integrable
on S). -/
noncomputable def chargeIn (ρ : (Fin 3 → ℝ) → ℝ) (S : Set (Fin 3 → ℝ)) : ℝ :=
  1 / (4 * Real.pi) * ∫ w in S, ρ w

end Einstein1905.Elektrodynamik
