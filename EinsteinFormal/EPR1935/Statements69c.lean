import EinsteinFormal.EPR1935.Defs69c

/-!
# Statements for Planar Half-Perimeter Width, Hand-Entered Matrices & Inner-Product Identities, leg 69c

Strictly proof-isolated statement file (imports only `Defs69c`). Each statement is a `Prop`, proved in `Proofs69c`:

* `EqPlanarMeanWidthAndSharedBitTriangle`: Cauchy half-perimeter angular average `(1 / 4) ∫_0^{2π} projSpan(θ) dθ`
  (`π / 2` times the `(1 / (2 π)) ∫_0^{2π}` directional mean width) for 2 and 3 points, collinear segment insertion,
  and algebraic identities for the hand-entered matrices `ghzFlatten3` and `triWireFlatten3` (no tensor product or
  matrix rank is formalized):
  (1) 2-point width: `planarMeanWidth2 a b = euclidDist2 a b` for all `a, b ∈ ℝ²`;
  (2) 3-point half-perimeter law:
      `planarMeanWidth3 a b c = (euclidDist2 a b + euclidDist2 b c + euclidDist2 c a) / 2`, strictly less than
      the perimeter `euclidDist2 a b + euclidDist2 b c + euclidDist2 c a` whenever `a ≠ b`;
  (3) collinear insertion on `[a, b]`: for any `t ∈ [0, 1]` and `d = (1 − t) a + t b`,
      `projSpan4 a b c d θ = projSpan3 a b c θ` for all `θ` and `planarMeanWidth4 a b c d = planarMeanWidth3 a b c`;
  (4) matrix identities for the hand-entered `2 × 4` matrix `ghzFlatten3` and `4 × 4` identity `triWireFlatten3`:
      `ghzFlatten3 * ghzFlatten3ᵀ = 1` (trace `2`), `triWireFlatten3.det = 1`, and `triWireFlatten3.trace = 4`.
* `EqSquareCutObstructionAndHadamardCAT0`: real-number comparison `2 √2 < 3`, unit-square violation (`8 > 4`) of
  the four-point squared quadrilateral inequality by the planar `ℓ¹` metric `hammingSquareDist`, and inner-product
  midpoint and four-point parallelogram-defect identities (Berg–Nikolaev `CAT(0)` four-point condition in real
  inner-product spaces `E`; `E` is not assumed complete):
  (1) arithmetic inequality `Real.sqrt (2 * 1) + Real.sqrt (1 * 2) = 2 * Real.sqrt 2 < 3 = Real.sqrt ((2 + 1) * (1 + 2))`
      (cut ranks and tensor direct sums are not formalized);
  (2) `hammingSquareDist` satisfies all metric-space axioms on `ℝ²` (non-negativity, `d p p = 0`, definiteness
      `d p q = 0 → p = q`, symmetry, triangle inequality) yet violates the four-point `CAT(0)` quadrilateral
      inequality on the unit square `(0,0), (1,0), (1,1), (0,1)` (`8 > 4`);
  (3) every real inner-product space `E` satisfies the midpoint (Apollonius) identity
      `‖z − x‖² + ‖z − y‖² = 2 ‖z − m‖² + ½ ‖x − y‖²` (`m = ½(x + y)`) and the four-point quadrilateral defect
      identity `‖A − B‖² + ‖B − C‖² + ‖C − D‖² + ‖D − A‖² − (‖A − C‖² + ‖B − D‖²) = ‖(A + C) − (B + D)‖²`,
      yielding `‖A − C‖² + ‖B − D‖² ≤ ‖A − B‖² + ‖B − C‖² + ‖C − D‖² + ‖D − A‖²` with equality iff `A + C = B + D`.

"Unprinted" means here: not in Einstein–Podolsky–Rosen (1935), Bell (1964), CHSH (1969),
Cirel'son (1980) or pp. 611–623 of Bohm (1951).
-/

namespace Einstein1935.EPR

open Matrix

/-- Unprinted: Cauchy half-perimeter angular average `(1 / 4) ∫_0^{2π} projSpan(θ) dθ` (`π / 2` times the
`(1 / (2 π)) ∫_0^{2π}` directional mean width) for 2 points (`= ‖a − b‖₂`) and 3 points (`= P / 2`, less than `P`
for `a ≠ b`), invariance under inserting a fourth point along `[a, b]`, and algebraic identities for the hand-entered
matrices `ghzFlatten3` (`2 × 4`) and `triWireFlatten3` (`4 × 4` identity; no tensor product or rank is formalized;
none of these clauses is in Einstein–Podolsky–Rosen (1935), Bell (1964), CHSH (1969), Cirel'son (1980) or
pp. 611–623 of Bohm (1951)). The
setting is that of the manuscript *Euclidean geometry in the asymptotic spectrum of tensors* (24 November 2026,
`github.com/openai/math`, `preprints/`), in which the price of a bit shared by sites on a Euclidean flat is the mean
width of their convex hull, half the perimeter for three sites, and copying the label to a point of the hull does not
change it; no result of that manuscript is formalized. -/
def EqPlanarMeanWidthAndSharedBitTriangle : Prop :=
  (∀ a b : Site2, planarMeanWidth2 a b = euclidDist2 a b) ∧
  (∀ a b c : Site2,
    planarMeanWidth3 a b c = (euclidDist2 a b + euclidDist2 b c + euclidDist2 c a) / 2 ∧
    (a ≠ b → planarMeanWidth3 a b c < euclidDist2 a b + euclidDist2 b c + euclidDist2 c a)) ∧
  (∀ (a b c : Site2) (t : ℝ), 0 ≤ t → t ≤ 1 →
    let d : Site2 := fun i => (1 - t) * a i + t * b i
    (∀ θ : ℝ, projSpan4 a b c d θ = projSpan3 a b c θ) ∧
    planarMeanWidth4 a b c d = planarMeanWidth3 a b c) ∧
  (ghzFlatten3 * ghzFlatten3ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (ghzFlatten3 * ghzFlatten3ᵀ).trace = 2 ∧
    triWireFlatten3.det = 1 ∧
    triWireFlatten3.trace = 4)

/-- Unprinted: Arithmetic comparison `2 √2 < 3`, metric axioms and unit-square four-point violation (`8 > 4`) for
the planar `ℓ¹` metric `hammingSquareDist`, and inner-product midpoint (Apollonius) and four-point parallelogram-defect
identities (Euler quadrilateral / Berg–Nikolaev `CAT(0)` condition) in any real inner-product space `E` (no tensor
cut rank or completeness of `E` is formalized; none of these clauses is in Einstein–Podolsky–Rosen (1935), Bell
(1964), CHSH (1969), Cirel'son (1980) or pp. 611–623 of Bohm (1951)). The square divided by its two midlines,
`2 √2` against `3`, and the four-point inequality (stated there for its spectral spaces) come from the manuscript
named at `EqPlanarMeanWidthAndSharedBitTriangle`; no result of it is formalized. -/
def EqSquareCutObstructionAndHadamardCAT0 : Prop :=
  (Real.sqrt (2 * 1) + Real.sqrt (1 * 2) = 2 * Real.sqrt 2 ∧
    Real.sqrt ((2 + 1) * (1 + 2)) = 3 ∧
    2 * Real.sqrt 2 < 3) ∧
  ((∀ p q r : Site2,
      0 ≤ hammingSquareDist p q ∧
      hammingSquareDist p p = 0 ∧
      (hammingSquareDist p q = 0 → p = q) ∧
      hammingSquareDist p q = hammingSquareDist q p ∧
      hammingSquareDist p r ≤ hammingSquareDist p q + hammingSquareDist q r) ∧
    let A : Site2 := ![0, 0]
    let B : Site2 := ![1, 0]
    let C : Site2 := ![1, 1]
    let D : Site2 := ![0, 1]
    hammingSquareDist A C ^ 2 + hammingSquareDist B D ^ 2 = 8 ∧
    hammingSquareDist A B ^ 2 + hammingSquareDist B C ^ 2 +
      hammingSquareDist C D ^ 2 + hammingSquareDist D A ^ 2 = 4 ∧
    hammingSquareDist A B ^ 2 + hammingSquareDist B C ^ 2 +
      hammingSquareDist C D ^ 2 + hammingSquareDist D A ^ 2 <
      hammingSquareDist A C ^ 2 + hammingSquareDist B D ^ 2) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (∀ x y z : E,
      let m : E := (1 / 2 : ℝ) • (x + y)
      ‖z - x‖ ^ 2 + ‖z - y‖ ^ 2 = 2 * ‖z - m‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2) ∧
    (∀ A B C D : E,
      ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2 + ‖C - D‖ ^ 2 + ‖D - A‖ ^ 2 -
        (‖A - C‖ ^ 2 + ‖B - D‖ ^ 2) = ‖(A + C) - (B + D)‖ ^ 2 ∧
      ‖A - C‖ ^ 2 + ‖B - D‖ ^ 2 ≤
        ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2 + ‖C - D‖ ^ 2 + ‖D - A‖ ^ 2 ∧
      (‖A - C‖ ^ 2 + ‖B - D‖ ^ 2 =
        ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2 + ‖C - D‖ ^ 2 + ‖D - A‖ ^ 2 ↔ A + C = B + D)))

end Einstein1935.EPR
