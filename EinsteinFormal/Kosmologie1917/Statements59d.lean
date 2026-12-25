import EinsteinFormal.Kosmologie1917.Defs59d

/-!
# Statements: the sphere and the elliptic space, leg 59d

A. Einstein, *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie*, Sitzungsberichte 1917, pp. 149–152.

Same layout as `EinsteinFormal.Kosmologie1917.Statements49`: each statement is a `Prop`, proved in
`EinsteinFormal.Kosmologie1917.Proofs59d`.

The paper has the sphere (10) and its volume `2π²R³` in (15). Pages 149–152 do not mention the elliptic space, the sphere
with opposite points identified. It is added here because the array (11) does not tell the two apart.

* `EqEllipticQuotient149`, for every `R > 0`:
  (i) the antipodal map of the sphere `S3 R` is continuous, its own inverse, and has no fixed point;
  (ii) the projection to `RP3 R` is continuous and surjective, the points over each point are exactly two, `p` and `−p`, and
       `RP3 R` is compact;
  (iii) the array (11) is even: `gam11 R (−ξ) = gam11 R ξ`;
  (iv) the image `rp3Loop R` of half a meridian is a closed curve in `RP3 R` that cannot be contracted to its initial point
       with both ends held there.
* `EqEllipticVolume152`, for every `R > 0`: on the open ball `ρ² < R²` the determinant of (11) is `R² / (R² − ρ²)`, its root is
  `volElem11 R ξ`, and the integral of `volElem11 R` over the ball is `π²R³`; twice that is the number of (15).

That the projection is a homeomorphism near every point is leg 59f.

Not stated here: a metric on `S3 R` or on `RP3 R`. (11) is an array of functions on the ball, and no clause connects the ball
with the sphere or the quotient. That `ξ ↦ (ξ, ±√(R² − ρ²))` carries it to the two halves of the sphere, and hence that `π²R³` is
the volume of the elliptic space, is the usual reading and not part of the statements. Nor are: that `RP3 R` is a
manifold, that the sphere is simply connected, and the fundamental group of `RP3 R`.
-/

namespace Einstein1917.Kosmologie

open Matrix Finset MeasureTheory Set

/-- Beside p. 149, "ein sphärischer Raum" (unprinted): for every `R > 0`, the quotient `RP3 R` of the sphere `S3 R` by the
antipodal map is compact, and exactly two points `p`, `−p` of the sphere lie over each of its points; the array (11) is even,
`gam11 R (-ξ) = gam11 R ξ`; and the projected half-meridian `rp3Loop R` is a closed curve that no homotopy
fixing its end points deforms into the constant curve. -/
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

/-- Beside (11), p. 150, and the volume `2π²R³` of (15), p. 152: for every `R > 0`, (i) at every point of `openBall3 R`,
`det (Matrix.of (gam11 R ξ)) = R² / (R² − ρ²)` and `√(det γ) = volElem11 R ξ = R / √(R² − ρ²)`;
(ii) the Lebesgue integral of `volElem11 R` over `openBall3 R` equals `π² R³`; (iii) twice the integral equals `2 π² R³`, the
number of (15). The ball is read as the coordinates of one half of the sphere; that reading is not part of the
statement. -/
def EqEllipticVolume152 : Prop :=
  ∀ R : ℝ, 0 < R →
    (∀ ξ ∈ openBall3 R,
      (Matrix.of (gam11 R ξ)).det = R ^ 2 / (R ^ 2 - rho2 ξ) ∧
      Real.sqrt (Matrix.of (gam11 R ξ)).det = volElem11 R ξ) ∧
    (∫ ξ in openBall3 R, volElem11 R ξ) = Real.pi ^ 2 * R ^ 3 ∧
    2 * (∫ ξ in openBall3 R, volElem11 R ξ) = 2 * Real.pi ^ 2 * R ^ 3

end Einstein1917.Kosmologie
