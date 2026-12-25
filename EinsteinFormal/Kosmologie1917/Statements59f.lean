import EinsteinFormal.Kosmologie1917.Defs59d

/-!
# Statements: the sphere and the elliptic space near a point, leg 59f

A. Einstein, *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie*, Sitzungsberichte 1917, pp. 149–152. As in
leg 59d, the elliptic space `RP3 R`, the sphere `S3 R` of (10) with opposite points identified, is not in those pages.

* `EqEllipticLocal`: near every point the projection `S3 R → RP3 R` is a homeomorphism onto an open set, so
  the two spaces cannot be told apart by the topology of a small region.

Not stated here: a metric on either space (nor is one in leg 59d); that `RP3 R` is a Hausdorff space or a manifold; that the projection is
a covering map in the sense of Mathlib.
-/

namespace Einstein1917.Kosmologie

/-- Beside p. 149, "ein sphärischer Raum" (unprinted): for every `R > 0`, (i) every point `p` of the sphere `S3 R` has an open
neighbourhood `V` that is disjoint from its image under the antipodal map and on which the projection to `RP3 R` is an open
embedding; (ii) the projection is a local homeomorphism. -/
def EqEllipticLocal : Prop :=
  ∀ R : ℝ, 0 < R →
    (∀ p : S3 R, ∃ V : Set (S3 R), IsOpen V ∧ p ∈ V ∧ Disjoint V (antipodal R '' V) ∧
      Topology.IsOpenEmbedding (V.domRestrict (projRP3 R))) ∧
    IsLocalHomeomorph (projRP3 R)

end Einstein1917.Kosmologie
