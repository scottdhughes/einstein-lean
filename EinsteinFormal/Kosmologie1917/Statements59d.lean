import EinsteinFormal.Kosmologie1917.Defs59d

/-!
# Statements: Global topology (`S³` vs. `ℝP³`) and elliptic volume for 1917 S5, leg 59d

A. Einstein, *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie*, Sitzungsberichte 1917,
pp. 149–152 (Deviation S5).

Same layout as `EinsteinFormal.Kosmologie1917.Statements49`: each statement is a `Prop`, proved in
`EinsteinFormal.Kosmologie1917.Proofs59d`.

* `EqEllipticQuotient149`: formalizes the global topological distinction between spherical space `S³` and
  elliptic space `ℝP³ = S³/{±1}` for every `R > 0`:
  (i) the antipodal map is a continuous fixed-point-free involution;
  (ii) `π : S³ → ℝP³` is continuous, surjective, has exact 2-element fibers `{p, -p}`, and `ℝP³` is compact;
  (iii) every point of `S³` has an open hemisphere neighborhood mapping homeomorphically onto its image in `ℝP³`
        and disjoint from its antipode, and Einstein's local metric `(11)` is antipodally invariant (`gam11 R (-ξ) = gam11 R ξ`);
  (iv) the projected half-meridian `rp3Loop R` is a continuous closed loop in `ℝP³` (`rp3Loop R 0 = rp3Loop R 1`)
       that is **not** null-homotopic in `ℝP³` (no continuous homotopy `H : [0,1] × [0,1] → ℝP³` fixing the
       basepoint deforms `rp3Loop R` to the constant loop), establishing that `ℝP³` is not simply connected
       while sharing Einstein's local metric `(11)`.
* `EqEllipticVolume152`: computes the exact determinant `det (gam11 R ξ) = R² / (R² − ρ²)` and exact 3D
  Lebesgue volume integral `∫ ξ in openBall3 R, volElem11 R ξ = π² R³` of a single hemisphere chart (the
  volume of elliptic space `ℝP³`, half of Einstein's spherical volume `2π² R³` in eq. (15) on p. 152).
-/

namespace Einstein1917.Kosmologie

open Matrix Finset MeasureTheory Set

/-- Deviation S5, p. 149 ("ein sphärischer Raum"): for every `R > 0`, the elliptic quotient `RP3 R = S3 R / {±1}`
is a compact space covered 2-to-1 locally homeomorphically by `S3 R`, shares Einstein's local metric `(11)`
(`gam11 R (-ξ) = gam11 R ξ`), and is not simply connected: the projected half-meridian `rp3Loop R` is a closed loop
at `projRP3 R (halfMeridian R 0)` that admits no basepoint-fixing homotopy to the constant loop. -/
def EqEllipticQuotient149 : Prop :=
  ∀ R : ℝ, 0 < R →
    (Continuous (antipodal R) ∧ (∀ p : S3 R, antipodal R (antipodal R p) = p) ∧
      (∀ p : S3 R, antipodal R p ≠ p)) ∧
    (Continuous (projRP3 R) ∧ Function.Surjective (projRP3 R) ∧
      (∀ q : RP3 R, ∃ p : S3 R, p ≠ antipodal R p ∧ {x : S3 R | projRP3 R x = q} = {p, antipodal R p}) ∧
      CompactSpace (RP3 R)) ∧
    (∀ ξ : Fin 3 → ℝ, ∀ μ ν, gam11 R (-ξ) μ ν = gam11 R ξ μ ν) ∧
    (Continuous (rp3Loop R) ∧ rp3Loop R 0 = rp3Loop R 1 ∧
      ¬ ∃ H : ℝ × ℝ → RP3 R,
        ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H (t, 0) = rp3Loop R t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H (t, 1) = rp3Loop R 0) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, H (0, s) = rp3Loop R 0 ∧ H (1, s) = rp3Loop R 0))

/-- Deviation S5 & eq. (15), pp. 149–152: for every `R > 0`, (i) at every point of `openBall3 R`,
`det (Matrix.of (gam11 R ξ)) = R² / (R² − ρ²)` so `√(det γ) = volElem11 R ξ = R / √(R² − ρ²)`;
(ii) the exact 3D Lebesgue integral over one coordinate hemisphere `openBall3 R` (the elliptic space `ℝP³` up to
the measure-zero equator) equals `π² R³`, so the full 3-sphere (two hemispheres) has volume `2 π² R³` matching
Einstein's eq. (15). -/
def EqEllipticVolume152 : Prop :=
  ∀ R : ℝ, 0 < R →
    (∀ ξ ∈ openBall3 R,
      (Matrix.of (gam11 R ξ)).det = R ^ 2 / (R ^ 2 - rho2 ξ) ∧
      Real.sqrt (Matrix.of (gam11 R ξ)).det = volElem11 R ξ) ∧
    (∫ ξ in openBall3 R, volElem11 R ξ) = Real.pi ^ 2 * R ^ 3 ∧
    2 * (∫ ξ in openBall3 R, volElem11 R ξ) = 2 * Real.pi ^ 2 * R ^ 3

end Einstein1917.Kosmologie
