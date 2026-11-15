import EinsteinFormal.Nov1915.Defs9

/-!
# Statements: *Erklärung der Perihelbewegung des Merkur* (18 November 1915), § 2, pp. 835–837

Same layout as `EinsteinFormal.Nov1915.Statements8`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs9`. Pages: pp. 835–837. Leg 8 formalized the bracket after (10), (7c) and (11) of these
pages; leg 10 takes the perihelion integral (pp. 838–839).

**The approximations of § 2.** The print counts α/r and the products (dx_σ/ds)(dx_τ/ds) as first order (footnote 1 of
p. 836) and keeps the accelerations "in Größen zweiter Ordnung genau". That two-parameter ordering is not encoded. Each
approximate step is stated instead as the print performs it, with the approximations it names ((6a), (6b), (6c), (9))
as definitions or premises, and with its remainder exact: `Eq7b` gives the dropped terms in closed form; `Eq9` bounds
e^{α/r} − (1 + α/r). Conservation laws ((8), (10), the energy line before (11)) and the change of time variable are
exact consequences of the equations of motion, stated as such.

**Misprint**, stated in corrected form: the first display of p. 836 has dx_τ/ds where its sum over σ needs dx_σ/ds.

Not formalized here: that the motion is planar (the print chooses polar coordinates "in der Bahnebene"; `Polar` is a
hypothesis); that w₁, w₂, w₃ are small against w₄ and that s = x₄ in the first approximation; the orders of the terms
dropped in (7b) for the true field (4b) rather than for the approximations (6a), (6c), (9); the normalization C = 1 in
(9); the perihelion integral and (12)–(14) (leg 10).
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4

/-- p. 835, (7) and (7a), and p. 836, "welche allein noch in Betracht kommen": for the field (4b), wherever r ≠ 0 and
for every velocity w = dx/ds, the right side of (7) keeps, exactly, only the terms in which the index 4 occurs twice or
not at all among σ, τ, ν. For ν = 1, 2, 3 it is Γ^ν_44 w₄² + Σ_{σ,τ=1}^{3} Γ^ν_στ w_σ w_τ; for ν = 4 it is
2 Σ_{σ=1}^{3} Γ^4_σ4 w_σ w₄; and Γ^4_44 = 0. Keeping only σ = τ = 4 (w₁, w₂, w₃ small against w₄ = 1) gives (7a):
d²x_ν/ds² = Γ^ν_44, whose first-order part is −(α/2) x_ν/r³ (`Eq6b`), and d²x₄/ds² = Γ^4_44 = 0. -/
def Eq7a : Prop :=
  ∀ (α : ℝ) (x w : Pt), rr x ≠ 0 →
    (∀ ν : Fin 4, ν ≠ 3 → rhs7 (g4b α) x w ν
      = Γ (g4b α) 3 3 ν x * w 3 ^ 2
        + ∑ σ : Fin 3, ∑ τ : Fin 3, Γ (g4b α) σ.castSucc τ.castSucc ν x * w σ.castSucc * w τ.castSucc)
    ∧ rhs7 (g4b α) x w 3 = 2 * ∑ σ : Fin 3, Γ (g4b α) σ.castSucc 3 3 x * w σ.castSucc * w 3
    ∧ Γ (g4b α) 3 3 3 x = 0

/-- pp. 835–836, (8) and (8a): under the Newtonian equations of (7a), d²x_ν/ds² = −(α/2) x_ν/r³ for ν = 1, 2, 3,
"liefern der Energie- und der Flächensatz": for a motion in the plane x₃ = 0 with polar coordinates r = ρ, φ,
½u² + Φ = A and r² dφ/ds = B for constants A, B, with Φ = −α/(2r) and u² = (dr² + r² dφ²)/ds² (8a). -/
def Eq8 : Prop :=
  ∀ (α : ℝ) (x v : ℝ → Pt) (ρ φ dρ dφ : ℝ → ℝ), Moves x v →
    (∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν) (-(α / 2) * x s ν / rr (x s) ^ 3) s) →
    Polar x ρ φ dρ dφ →
    ∃ A B : ℝ, ∀ s, 1 / 2 * (dρ s ^ 2 + ρ s ^ 2 * dφ s ^ 2) + -(α / (2 * ρ s)) = A ∧ ρ s ^ 2 * dφ s = B

/-- p. 836, first display, with (6b)'s first-order Γ^4_σ4 = −(α/2) x_σ/r³: along a motion, at an s where r ≠ 0, the
g₄₄ = 1 − α/r of (4b) has dg₄₄/ds = α Σ_σ x_σ (dx_σ/ds)/r³, and 2 Σ_σ Γ^4_σ4 (dx_σ/ds)(dx₄/ds) =
−(dg₄₄/ds)(dx₄/ds). The print has dx_τ/ds for the dx_σ/ds of the sum. -/
def Eq836 : Prop :=
  ∀ (α : ℝ) (x v : ℝ → Pt) (s : ℝ), rr (x s) ≠ 0 → (∀ ν, HasDerivAt (fun s => x s ν) (v s ν) s) →
    HasDerivAt (fun s => g4b α (x s) 3 3) (α * xv (x s) (v s) / rr (x s) ^ 3) s
    ∧ 2 * ∑ σ : Fin 3, -(α / 2) * x s σ.castSucc / rr (x s) ^ 3 * v s σ.castSucc * v s 3
        = -(α * xv (x s) (v s) / rr (x s) ^ 3) * v s 3

/-- p. 836, (9): along a motion with radius ρ(s) > 0, so that g₄₄ = 1 − α/ρ and dg₄₄/ds = α ρ′/ρ², the equation d²x₄/ds²
= −(dg₄₄/ds)(dx₄/ds) of the first display has exactly the solutions dx₄/ds = C e^{α/ρ}, C constant; and "in Größen
erster Ordnung genau" e^{α/ρ} = 1 + α/ρ, with error at most (α/ρ)² where |α| ≤ ρ. (9), dx₄/ds = 1 + α/r, is the case C =
1; the print does not state C. C = 1 normalizes the scale of s: with s the proper time ("Eigenzeit", p. 837) the line
element of (4b) (`g4b_norm`) gives C = 1 + A to first order, A the energy constant of (8), which the change of variable
s√(1 − 2A) on p. 837 compensates to the paper's order. -/
def Eq9 : Prop :=
  ∀ (α : ℝ) (ρ dρ v4 dv4 : ℝ → ℝ),
    (∀ s, 0 < ρ s ∧ HasDerivAt ρ (dρ s) s ∧ HasDerivAt v4 (dv4 s) s) →
    (∀ s, dv4 s = -(α * dρ s / ρ s ^ 2) * v4 s) →
    (∃ C : ℝ, ∀ s, v4 s = C * Real.exp (α / ρ s))
    ∧ ∀ s, |α| ≤ ρ s → |Real.exp (α / ρ s) - (1 + α / ρ s)| ≤ (α / ρ s) ^ 2

/-- p. 836, a) and b), and p. 837, (7b), "in Größen zweiter Ordnung genau", for ν = 1, 2, 3 at a point with r ≠ 0 and
velocity v (dr/ds = Σ_σ x_σ v_σ/r):
* a) with (6c) and (9), Γ^ν_44 (dx₄/ds)² = −(α/2)(x_ν/r³)(1 + α/r) + R;
* b) with (6a), Σ_{σ,τ=1}^{3} Γ^ν_στ v_σ v_τ = −(α x_ν/r³) Σ_στ (δ_στ − (3/2) x_σ x_τ/r²) v_σ v_τ;
* "Die Summation ergibt" −(α x_ν/r³)(u² − (3/2)(dr/ds)²);
* a) + b) is the right side of (7b), −(α/2)(x_ν/r³)(1 + α/r + 2u² − 3(dr/ds)²), plus the same R.

R = (α/2)(x_ν/r³)(α/r)²(1 + α/r) is of third order in the print's counting. The mixed terms Γ^ν_σ4 vanish
(`Eq7a`). -/
def Eq7b : Prop :=
  ∀ (α : ℝ) (x v : Pt) (ν : Fin 4), rr x ≠ 0 → ν ≠ 3 →
    Γ6c α ν x * (1 + α / rr x) ^ 2
      = -(α / 2) * x ν / rr x ^ 3 * (1 + α / rr x) + α / 2 * x ν / rr x ^ 3 * (α / rr x) ^ 2 * (1 + α / rr x)
    ∧ ∑ σ : Fin 3, ∑ τ : Fin 3, Γ6a α σ.castSucc τ.castSucc ν x * v σ.castSucc * v τ.castSucc
      = -(α * x ν / rr x ^ 3) * ∑ σ : Fin 3, ∑ τ : Fin 3,
          ((if σ = τ then 1 else 0) - 3 / 2 * (x σ.castSucc * x τ.castSucc) / rr x ^ 2) * v σ.castSucc * v τ.castSucc
    ∧ ∑ σ : Fin 3, ∑ τ : Fin 3, Γ6a α σ.castSucc τ.castSucc ν x * v σ.castSucc * v τ.castSucc
      = -(α * x ν / rr x ^ 3) * (u2 v - 3 / 2 * (xv x v / rr x) ^ 2)
    ∧ Γ6c α ν x * (1 + α / rr x) ^ 2
        + ∑ σ : Fin 3, ∑ τ : Fin 3, Γ6a α σ.castSucc τ.castSucc ν x * v σ.castSucc * v τ.castSucc
      = -(α / 2) * x ν / rr x ^ 3 * br7b α (rr x) (u2 v) (xv x v / rr x)
        + α / 2 * x ν / rr x ^ 3 * (α / rr x) ^ 2 * (1 + α / rr x)

/-- p. 837, "Nebenbei sei bemerkt, daß (7b) und (9) für den Fall der Kreisbewegung keine Abweichungen vom dritten
KEPLERschen Gesetze ergeben": on a circle of radius r > |α| traversed with dφ/ds = w (so dr/ds = 0, u = r w and
d²x_ν/ds² = −w² x_ν), (7b) is r w² = (α/(2r²))(1 + α/r + 2(r w)²). With dx₄/ds = 1 + α/r from (9), the angular
velocity in the time x₄ is ω = w/(1 + α/r), and then r³ω² = (α/2)/(1 − (α/r)²): Kepler's r³ω² = α/2, which the
Newtonian (7a) gives exactly, up to a factor 1 + (α/r)² + …, beyond the accuracy of (7b). -/
def EqKepler : Prop :=
  ∀ (α r w : ℝ), |α| < r →
    r * w ^ 2 = α / (2 * r ^ 2) * (1 + α / r + 2 * (r * w) ^ 2) →
    r ^ 3 * (w / (1 + α / r)) ^ 2 = α / 2 / (1 - (α / r) ^ 2)

/-- p. 837, (10), "Aus (7b) folgt zunächst die exakte Gültigkeit der Gleichung r² dφ/ds = B": the right side of (7b)
is x_ν times a scalar, so along any motion obeying (7b) in the plane x₃ = 0, r² dφ/ds is constant, exactly. -/
def Eq10 : Prop :=
  ∀ (α : ℝ) (x v : ℝ → Pt) (ρ φ dρ dφ : ℝ → ℝ), Moves x v →
    (∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν)
      (-(α / 2) * x s ν / rr (x s) ^ 3 * br7b α (rr (x s)) (u2 (v s)) (xv (x s) (v s) / rr (x s))) s) →
    Polar x ρ φ dρ dφ →
    ∃ B : ℝ, ∀ s, ρ s ^ 2 * dφ s = B

/-- p. 837, "Wählt man endlich s√(1 − 2A) als Zeitvariable, und nennt man letztere wieder s, so hat man bei etwas
geänderter Bedeutung der Konstanten B" (7c): let a motion in the plane x₃ = 0 obey (7b) with its bracket replaced by
1 − 2A + 3B²/r² (`EqBracket`), with r² dφ/ds = B along it. Let k = √(1 − 2A) (k > 0, k² = 1 − 2A) and t = k s the
new time. Then y(t) = x(t/k) has dy_ν/dt = (dx_ν/ds)/k and d²y_ν/dt² = −(α/2)(y_ν/r³)(1 + 3(B/k)²/r²) = −∂Φ/∂y_ν,
with the Φ of (7c) for the constant B/k (`Eq7c`), and r² dφ/dt = B/k: the changed meaning of B is B/√(1 − 2A). -/
def Eq7c_time : Prop :=
  ∀ (α A B k : ℝ) (x v : ℝ → Pt) (ρ φ dρ dφ : ℝ → ℝ), 0 < k → k ^ 2 = 1 - 2 * A → Moves x v →
    (∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν)
      (-(α / 2) * x s ν / rr (x s) ^ 3 * (1 - 2 * A + 3 * B ^ 2 / rr (x s) ^ 2)) s) →
    Polar x ρ φ dρ dφ → (∀ s, ρ s ^ 2 * dφ s = B) →
    ∀ t, (∀ ν, ν ≠ 3 →
        HasDerivAt (fun t => x (t / k) ν) (v (t / k) ν / k) t
        ∧ HasDerivAt (fun t => v (t / k) ν / k)
            (-(α / 2) * x (t / k) ν / rr (x (t / k)) ^ 3 * (1 + 3 * (B / k) ^ 2 / rr (x (t / k)) ^ 2)) t
        ∧ -(α / 2) * x (t / k) ν / rr (x (t / k)) ^ 3 * (1 + 3 * (B / k) ^ 2 / rr (x (t / k)) ^ 2)
            = -pd (fun y => Phi7c α (B / k) (rr y)) ν (x (t / k)))
      ∧ HasDerivAt (fun t => φ (t / k)) (dφ (t / k) / k) t
      ∧ ρ (t / k) ^ 2 * (dφ (t / k) / k) = B / k

/-- p. 837, "Aus (7c) erhält man zunächst (dr² + r² dφ²)/ds² = 2A − 2Φ": along a motion under (7c),
d²x_ν/ds² = −∂Φ/∂x_ν with Φ = −(α/(2r))[1 + B²/r²], in the plane x₃ = 0, the energy ½u² + Φ is constant; calling it
A, (dr² + r² dφ²)/ds² = 2A − 2Φ. This is the energy premise of `Eq11` (leg 8). -/
def EqEnergy7c : Prop :=
  ∀ (α B : ℝ) (x v : ℝ → Pt) (ρ φ dρ dφ : ℝ → ℝ), Moves x v →
    (∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν) (-pd (fun y => Phi7c α B (rr y)) ν (x s)) s) →
    Polar x ρ φ dρ dφ →
    ∃ A : ℝ, ∀ s, dρ s ^ 2 + ρ s ^ 2 * dφ s ^ 2 = 2 * A - 2 * Phi7c α B (ρ s)

end Einstein1915.Nov18
