import EinsteinFormal.Kosmologie1917.Defs49

/-!
# Definitions: the sphere and the elliptic space, leg 59d

A. Einstein, *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie*, Sitzungsberichte 1917,
pp. 149–152: "ein sphärischer Raum", the sphere (10). The elliptic space, the sphere with opposite points identified, is
not in those pages.

Definitions:
* `S3 R` — the 3-sphere `{p : Fin 4 → ℝ // sumSq p = R ^ 2}` ; for `R > 0` the sphere of radius `R`.
* `antipodal R` — the antipodal map `p ↦ -p` on `S3 R`.
* `antipodalSetoid R` — the equivalence relation `p ~ q ↔ p = q ∨ p = antipodal R q`.
* `RP3 R` — the elliptic space `Quotient (antipodalSetoid R)` with its quotient topology.
* `projRP3 R` — the projection `S3 R → RP3 R`.
* `volElem11 R ξ` — `R / √(R² − ρ²)`; for `R > 0` and `ρ² < R²` this is `√(det γ_μν)` of (11).
* `openBall3 R` — `{ξ : Fin 3 → ℝ | rho2 ξ < R ^ 2}`.
-/

namespace Einstein1917.Kosmologie

open Matrix Finset MeasureTheory

/-- For `R > 0`, the 3-sphere of radius `R` in `ℝ⁴`, equation (10) of p. 149. -/
def S3 (R : ℝ) : Type := {p : Fin 4 → ℝ // sumSq p = R ^ 2}

instance (R : ℝ) : TopologicalSpace (S3 R) := inferInstanceAs (TopologicalSpace {p : Fin 4 → ℝ // sumSq p = R ^ 2})

/-- The antipodal involution `p ↦ -p` on `S3 R`. -/
def antipodal (R : ℝ) (p : S3 R) : S3 R :=
  ⟨-p.1, by
    have hp := p.2
    simp only [sumSq, Pi.neg_apply, neg_sq]
    exact hp⟩

/-- Antipodal equivalence relation on `S3 R`: `p ≈ q ↔ p = q ∨ p = antipodal R q`. -/
def antipodalSetoid (R : ℝ) : Setoid (S3 R) where
  r p q := p = q ∨ p = antipodal R q
  iseqv :=
    { refl := fun p => Or.inl rfl
      symm := by
        rintro p q (rfl | h)
        · exact Or.inl rfl
        · right; apply Subtype.ext; simp [h, antipodal]
      trans := by
        rintro p q r (rfl | hpq) (rfl | hqr)
        · exact Or.inl rfl
        · exact Or.inr hqr
        · exact Or.inr hpq
        · left; apply Subtype.ext; simp [hpq, hqr, antipodal] }

/-- The elliptic space `S³ / {±1}` as a topological space; no metric is defined on it. -/
def RP3 (R : ℝ) : Type := Quotient (antipodalSetoid R)

instance (R : ℝ) : TopologicalSpace (RP3 R) :=
  inferInstanceAs (TopologicalSpace (Quotient (antipodalSetoid R)))

/-- The projection `S³ → ℝP³` that sends a point to its class. -/
def projRP3 (R : ℝ) : S3 R → RP3 R := Quotient.mk (antipodalSetoid R)

/-- A great circle of `S³`; for `t` from `0` to `1` it runs from the pole `(0,0,0,R)` to the opposite pole `(0,0,0,-R)`. -/
noncomputable def halfMeridian (R : ℝ) (t : ℝ) : S3 R :=
  ⟨![R * Real.sin (Real.pi * t), 0, 0, R * Real.cos (Real.pi * t)], by
    simp only [sumSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
    nlinarith⟩

/-- Its projection to `ℝP³`; for `t` from `0` to `1` a closed loop, since the two poles have the same image. -/
noncomputable def rp3Loop (R : ℝ) (t : ℝ) : RP3 R := projRP3 R (halfMeridian R t)

/-- The open coordinate 3-ball `{ξ : Fin 3 → ℝ | ρ²(ξ) < R²}` of a single hemisphere chart. -/
def openBall3 (R : ℝ) : Set (Fin 3 → ℝ) := {ξ | rho2 ξ < R ^ 2}

/-- `R / √(R² − ρ²)`: for `R > 0` the volume density of the array (11) on the coordinate ball `ρ² < R²`. -/
noncomputable def volElem11 (R : ℝ) (ξ : Fin 3 → ℝ) : ℝ := R / Real.sqrt (R ^ 2 - rho2 ξ)

end Einstein1917.Kosmologie
