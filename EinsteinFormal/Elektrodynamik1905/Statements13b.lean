import EinsteinFormal.Elektrodynamik1905.Defs13b

/-!
# Statements: a moving rigid body of any shape (1905, § 4, p. 903), leg 13b

A. Einstein, *Zur Elektrodynamik bewegter Körper*, p. 903, the sentences after the ellipsoid. `Eq903Sphere` (leg 13) has the
sphere; here the body is any set `B` of points at rest in k, bounded where its dimensions are compared. The statement is a `Prop`, proved in
`EinsteinFormal.Elektrodynamik1905.Proofs13b`.

The place of the body in K at the time t is `regionK V v B t` (leg 18): the points (x, y, z) whose event (x, y, z, t) has its
(ξ, η, ζ) in `B`. "Dimension" is read as the diameter of the projection to the axis (`extent`), so that it has a sense for a
body of any shape; the first clause gives the region itself and does not depend on that reading. For v = V the transformation
has the factor 1/0. "Für v = V schrumpfen … in flächenhafte Gebilde zusammen" is therefore read as a limit: the X-dimension tends
to 0 as v → V from below. That is less than a plane figure at v = V.

Not stated here: rigidity as a property of bodies (the body is at rest in k, its shape there is given); "Für
Überlichtgeschwindigkeiten werden unsere Überlegungen sinnlos"; the same for bodies at rest in K seen from k (`Eq903Rest`
has the coordinates).
-/

namespace Einstein1905.Elektrodynamik

/-- p. 903: "Während also die Y- und Z-Dimension der Kugel (also auch jedes starren Körpers von beliebiger Gestalt) durch die
Bewegung nicht modifiziert erscheinen, erscheint die X-Dimension im Verhältnis 1 : √(1 − (v/V)²) verkürzt, also um so stärker,
je größer v ist. Für v = V schrumpfen alle bewegten Objekte — vom „ruhenden“ System aus betrachtet — in flächenhafte Gebilde
zusammen." For |v| < V: (i) the region of a body `B` at rest in k is, at the time t of K, the image of `B` under
(ξ, η, ζ) ↦ (√(1 − (v/V)²) ξ + vt, η, ζ); (ii) for a bounded `B` it is bounded, its X-dimension is √(1 − (v/V)²) times that of
`B`, its Y- and Z-dimensions are those of `B`; (iii) for |v| < |v′| < V and a bounded `B` whose X-dimension is
not 0 the X-dimension is smaller at v′ than at v; (iv) for a bounded `B` and V > 0 it tends to 0 as v → V from below. -/
def Eq903Body : Prop :=
  (∀ (V v t : ℝ) (B : Set (Fin 3 → ℝ)), |v| < V →
    regionK V v B t = (fun p : Fin 3 → ℝ => ![Real.sqrt (1 - (v / V) ^ 2) * p 0 + v * t, p 1, p 2]) '' B) ∧
  (∀ (V v t : ℝ) (B : Set (Fin 3 → ℝ)), |v| < V → Bornology.IsBounded B →
    Bornology.IsBounded (regionK V v B t) ∧
    extent 0 (regionK V v B t) = Real.sqrt (1 - (v / V) ^ 2) * extent 0 B ∧
    extent 1 (regionK V v B t) = extent 1 B ∧ extent 2 (regionK V v B t) = extent 2 B) ∧
  (∀ (V v v' t t' : ℝ) (B : Set (Fin 3 → ℝ)), |v| < |v'| → |v'| < V → Bornology.IsBounded B → 0 < extent 0 B →
    extent 0 (regionK V v' B t') < extent 0 (regionK V v B t)) ∧
  (∀ (V t : ℝ) (B : Set (Fin 3 → ℝ)), 0 < V → Bornology.IsBounded B →
    Filter.Tendsto (fun v => extent 0 (regionK V v B t)) (nhdsWithin V (Set.Iio V)) (nhds 0))

end Einstein1905.Elektrodynamik
