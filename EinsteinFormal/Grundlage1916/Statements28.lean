import EinsteinFormal.Grundlage1916.Defs28

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 12, pp. 799–801, leg 28

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 12 "Der Riemann-Christoffelsche Tensor": the field A_{μν} of p.
799 (the Erweiterung (26) of a four-vector, set into (27)); the three-row display of A_{μστ}, (42) and (43) on p. 800;
(44) on p. 801, as printed, with the sentences of pp. 799–801 quoted in the docstrings.

Readings, stated once:
* The layer is that of legs 25–27 (`chr23`, `ext1`, `ext2`, `sqrtg`, `gup`, `cov1`, `cov2`, `covN`, `mixedN`). The
  four-vector field A of p. 799 is covariant (`A z μ` = A_μ at z). A_{μστ} is `Amst`, (27) of the field (26) of A;
  the print's first term ∂²A_μ/∂x_σ∂x_τ is `pd2 (A μ) σ τ` (∂/∂x_τ of ∂A_μ/∂x_σ), the form the expansion produces.
* B^ϱ_{μστ} is `B43` (the contravariant index ϱ first). Its law is leg 22's `mixedN` with three covariant indices and
  one contravariant. The prose of p. 800 names the tensor R^ϱ_{μστ} twice ("so verschwinden alle R^ϱ_{μστ}", "Der
  Tensorcharakter von R^ϱ_{μστ}") where (42) and (43) have B^ϱ_{μστ}; it is read as B.
* (44): the first term of S_{μν} is printed with a single ∂ in the numerator over ∂x_μ ∂x_ν; it is read as
  ∂² lg√−g/∂x_μ∂x_ν (`S44`). The printed form is not a well-formed derivative and has no control. lg is the natural
  logarithm.
* "Wählt man statt des ursprünglichen Koordinatensystems ein beliebiges neues, so werden die auf letzteres bezogenen
  g_{μν} nicht Konstanten sein" does not hold for every new system (a linear substitution keeps constants); it is read
  as "in general": the third part of `EqFlatNecessary` gives a substitution for which the g_{μν} are not constant, its
  fourth part one for which they are. "In general" is not a genericity theorem: each part gives one substitution.
* Regularity and symmetry are carried inline, each docstring stating its hypotheses. `EqExtG` assumes g_{μν} symmetric
  on an open set containing y and g ≠ 0 at y, and no differentiability. `EqAmst`, `Eq42` and `EqNoDerivatives` assume
  g_{μν} and A_μ (for `EqNoDerivatives` also its second field A₂) C² at y, g_{μν} symmetric on an open set containing y
  and g ≠ 0 at y. `EqSymTerms` carries for each part its own hypotheses. `Eq44` assumes g_{μν} C² at y, symmetric on an
  open set containing y and g < 0 at y; `EqCoordChoice` assumes √−g = 1 on an open set containing y, its second part
  also the symmetry and C² of `Eq44`.
* A change of coordinates is a bijection e of the whole coordinate space, J = `jac e y`, g′ the law (11) of g at every
  point. `EqAmstTensor` takes e and its inverse C² (as legs 25–27), g_{μν} and A_μ C² on the whole space, g_{μν}
  symmetric and g ≠ 0 everywhere, A′ the law (7) of A at every point. `EqRiemTensor`, `Eq44Tensor` and the second part
  of `EqFlatNecessary` take e and its inverse C³ and the same conditions on g: the proof by the print's route sets in
  the field A_ϱ = Σ_σ (∂x′_σ/∂x_ϱ) a′_σ, which is C² when e is C³. These hypotheses are sufficient; the lemmas of
  `Proofs28.lean` show five of them needed, each dropped or weakened with the others kept and refuted at one witness.
* "vermöge der Resultate des § 7" is the step from the law of the contraction with every vector to the law of B, at
  one point, for a nonsingular J: `EqQuotientB`.

Stated in other legs: footnote 1) of p. 801, "Die Mathematiker haben bewiesen, daß diese Bedingung auch eine
*hinreichende* ist" (leg 28b, near a point); the tensor law of B^ϱ_{μστ} for changes of coordinates between open
regions, and the necessary and the sufficient condition as one equivalence (leg 28c).

Not formalized here: "In unserem Problem entspricht dies dem Falle, daß bei passender Wahl des
Koordinatensystems in endlichen Gebieten die spezielle Relativitätstheorie gilt" (p. 801, physics); "Es ist schon in § 8
im Anschluß an Gleichung (18a) bemerkt worden, daß die Koordinatenwahl mit Vorteil so getroffen werden kann, daß √−g = 1
wird" (the existence of such coordinates, a remark of § 8; near any point for a metric of class C³, leg 80d); "Ein Blick auf die in den beiden letzten Paragraphen
erlangten Gleichungen zeigt, daß durch eine solche Wahl die Bildungsgesetze der Tensoren eine bedeutende Vereinfachung
erfahren" beyond S_{μν} = 0; "Ich will deshalb im folgenden alle Beziehungen in der vereinfachten Form angeben" (a
plan); "welcher in der darzulegenden Theorie eine fundamentale Rolle spielt" and "Es ist dann ein Leichtes, auf die
*allgemein* kovarianten Gleichungen zurückzugreifen, falls dies in einem speziellen Falle erwünscht erscheint" (p. 801).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 br)

/-- p. 799, "Man setzt in (27) statt des beliebig gegebenen Tensors A_{μν} den Fundamentaltensor der g_{μν} ein und
erhält dadurch einen neuen Tensor, nämlich die Erweiterung des Fundamentaltensors. Man überzeugt sich jedoch leicht,
daß diese letztere identisch verschwindet": for g_{μν} symmetric on an open set U containing y and g ≠ 0 at y, (27) of
the field g vanishes at y. No differentiability is assumed. -/
def EqExtG : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (g y).det ≠ 0 → ∀ μ ν σ, ext2 g g y μ ν σ = 0

/-- p. 800, the display "A_{μστ} = ∂²A_μ/∂x_σ∂x_τ − {μσ, ϱ} ∂A_ϱ/∂x_τ − {μτ, ϱ} ∂A_ϱ/∂x_σ − {στ, ϱ} ∂A_μ/∂x_ϱ
+ [−∂/∂x_τ {μσ, ϱ} + {μτ, α}{ασ, ϱ} + {στ, α}{αμ, ϱ}] A_ϱ", after "Man setze in (27) A_{μν} = ∂A_μ/∂x_ν − {μν, ϱ} A_ϱ,
d. h. die Erweiterung des Vierervektors A_ν ein. Dann erhält man (bei etwas geänderter Benennung der Indizes) den
Tensor dritten Ranges" (pp. 799–800): for g_{μν} C² at y, symmetric on an open set U containing y, g ≠ 0 at y, and A_μ
C² at y. -/
def EqAmst : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (U : Set Pt) (y : Pt), IsOpen U →
  y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) → (g y).det ≠ 0 →
  (∀ μ, ContDiffAt ℝ 2 (fun z => A z μ) y) → ∀ μ σ τ,
    Amst g A y μ σ τ = pd2 (fun z => A z μ) σ τ y
      - ∑ ρ, chr23 g μ σ ρ y * pd (fun z => A z ρ) τ y - ∑ ρ, chr23 g μ τ ρ y * pd (fun z => A z ρ) σ y
      - ∑ ρ, chr23 g σ τ ρ y * pd (fun z => A z μ) ρ y
      + ∑ ρ, (-pd (chr23 g μ σ ρ) τ y + ∑ α, chr23 g μ τ α y * chr23 g α σ ρ y
          + ∑ α, chr23 g σ τ α y * chr23 g α μ ρ y) * A y ρ

/-- p. 800, "den Tensor dritten Ranges" and "Dieser Ausdruck ladet zur Bildung des Tensors A_{μστ} − A_{μτσ} ein":
for a change of coordinates e (C² both ways), g′ the law (11) of g, A′ the law (7) of A, g_{μν} and A_μ C² on the
whole space, g_{μν} symmetric and g ≠ 0 everywhere, A_{μστ} of g′, A′ at e(y) is the law of rank 3 (leg 22) of
A_{μστ} of g, A at y, and so is A_{μστ} − A_{μτσ}. -/
def EqAmstTensor : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (A A' : Pt → Fin 4 → ℝ) (y : Pt),
  ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ z, A' (e z) = cov1 (jac e z) (A z)) → (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) →
  (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) → (∀ μ, ContDiff ℝ 2 (fun z => A z μ)) → ∀ μ σ τ,
    Amst g' A' (e y) μ σ τ = covN (jac e y) (fun i => Amst g A y (i 0) (i 1) (i 2)) ![μ, σ, τ] ∧
    Amst g' A' (e y) μ σ τ - Amst g' A' (e y) μ τ σ
      = covN (jac e y) (fun i => Amst g A y (i 0) (i 1) (i 2) - Amst g A y (i 0) (i 2) (i 1)) ![μ, σ, τ]

/-- p. 800, "Denn dabei heben sich folgende Terme des Ausdruckes für A_{μστ} gegen solche von A_{μτσ} weg: das erste
Glied, das vierte Glied, sowie das dem letzten Term in der eckigen Klammer entsprechende Glied; denn alle diese sind in
σ und τ symmetrisch. Gleiches gilt von der Summe des zweiten und dritten Gliedes": the first term is symmetric in σ
and τ for A_μ C² at y; the fourth term and the last term in the bracket (for each ϱ) for g_{μν} symmetric on an open set
U containing y; the sum of the second and third terms for every g and A. -/
def EqSymTerms : Prop :=
  (∀ (A : Pt → Fin 4 → ℝ) (y : Pt) (μ : Fin 4), ContDiffAt ℝ 2 (fun z => A z μ) y →
    ∀ σ τ, pd2 (fun z => A z μ) σ τ y = pd2 (fun z => A z μ) τ σ y) ∧
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → ∀ μ σ τ,
      ∑ ρ, chr23 g σ τ ρ y * pd (fun z => A z μ) ρ y = ∑ ρ, chr23 g τ σ ρ y * pd (fun z => A z μ) ρ y ∧
      ∀ ρ, ∑ α, chr23 g σ τ α y * chr23 g α μ ρ y = ∑ α, chr23 g τ σ α y * chr23 g α μ ρ y) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt) (μ σ τ : Fin 4),
    ∑ ρ, chr23 g μ σ ρ y * pd (fun z => A z ρ) τ y + ∑ ρ, chr23 g μ τ ρ y * pd (fun z => A z ρ) σ y
      = ∑ ρ, chr23 g μ τ ρ y * pd (fun z => A z ρ) σ y + ∑ ρ, chr23 g μ σ ρ y * pd (fun z => A z ρ) τ y

/-- (42), p. 800, "Wir erhalten also A_{μστ} − A_{μτσ} = B^ϱ_{μστ} A_ϱ", with B^ϱ_{μστ} of (43): for g_{μν} C² at y,
symmetric on an open set U containing y, g ≠ 0 at y, and A_μ C² at y; summed over ϱ. -/
def Eq42 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (U : Set Pt) (y : Pt), IsOpen U →
  y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) → (g y).det ≠ 0 →
  (∀ μ, ContDiffAt ℝ 2 (fun z => A z μ) y) → ∀ μ σ τ,
    Amst g A y μ σ τ - Amst g A y μ τ σ = ∑ ρ, B43 g y ρ μ σ τ * A y ρ

/-- p. 800, "Wesentlich ist an diesem Resultat, daß auf der rechten Seite von (42) nur die A_ϱ, aber nicht mehr ihre
Ableitungen auftreten": under the hypotheses of `Eq42`, two fields A, A₂ with the same components at y have the same
A_{μστ} − A_{μτσ} at y, whatever their derivatives. -/
def EqNoDerivatives : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A A₂ : Pt → Fin 4 → ℝ) (U : Set Pt) (y : Pt),
  IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) →
  (g y).det ≠ 0 → (∀ μ, ContDiffAt ℝ 2 (fun z => A z μ) y) → (∀ μ, ContDiffAt ℝ 2 (fun z => A₂ z μ) y) →
  A y = A₂ y → ∀ μ σ τ, Amst g A y μ σ τ - Amst g A y μ τ σ = Amst g A₂ y μ σ τ - Amst g A₂ y μ τ σ

/-- p. 800, "Aus dem Tensorcharakter von A_{μστ} − A_{μτσ} in Verbindung damit, daß A_ϱ ein frei wählbarer Vierervektor
ist, folgt, vermöge der Resultate des § 7, daß B^ϱ_{μστ} ein Tensor ist", the step at one point: for a nonsingular J
and arrays B, B′ with three covariant indices and one contravariant (`MTensor 3 1`, `B i ![ϱ]` = B^ϱ_{i₁i₂i₃}), if for
every four-vector A the contraction Σ_ϱ B′^ϱ A′_ϱ with the law (7) of A is the law of rank 3 of Σ_ϱ B^ϱ A_ϱ, then B′ is
the law (`mixedN`) of B. -/
def EqQuotientB : Prop := ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (B B' : MTensor 3 1), J.det ≠ 0 →
  (∀ A : Fin 4 → ℝ, (fun i => ∑ ρ, B' i ![ρ] * cov1 J A ρ) = covN J (fun i => ∑ ρ, B i ![ρ] * A ρ)) →
  B' = mixedN J B

/-- p. 800, "daß B^ϱ_{μστ} ein Tensor ist (Riemann-Christoffelscher Tensor)": for a change of coordinates e (C³ both
ways), g′ the law (11) of g, g_{μν} C² on the whole space, symmetric and g ≠ 0 everywhere, (43) of g′ at e(y) is the
law (`mixedN`, three covariant indices and one contravariant) of (43) of g at y. -/
def EqRiemTensor : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (y : Pt),
  ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) → (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) →
  ∀ ρ μ σ τ, B43 g' (e y) ρ μ σ τ
    = mixedN (jac e y) (fun (i : Fin 3 → Fin 4) (i' : Fin 1 → Fin 4) => B43 g y (i' 0) (i 0) (i 1) (i 2))
        ![μ, σ, τ] ![ρ]

/-- p. 800, "Wenn das Kontinuum so beschaffen ist, daß es ein Koordinatensystem gibt, bezüglich dessen die g_{μν}
Konstanten sind, so verschwinden alle R^ϱ_{μστ}. Wählt man statt des ursprünglichen Koordinatensystems ein beliebiges
neues, so werden die auf letzteres bezogenen g_{μν} nicht Konstanten sein. Der Tensorcharakter von R^ϱ_{μστ} bringt es
aber mit sich, daß diese Komponenten auch in dem beliebig gewählten Bezugssystem sämtlich verschwinden. Das Verschwinden
des Riemannschen Tensors ist also eine notwendige Bedingung dafür, daß durch geeignete Wahl des Bezugssystems die
Konstanz der g_{μν} herbeigeführt werden kann" (pp. 800–801), R read as B: for constant g_{μν}, (43) vanishes
everywhere; for a constant symmetric G with det G ≠ 0, a change of coordinates e (C³ both ways) and g′ the law (11) of
G, (43) of g′ vanishes everywhere; the field (4) (`flatMetric`) under x′₂ = x₂ + x₁² (`bend`) has g′ not constant; under
the linear x′ = 2x (`dil2`) it is constant, ¼ of the original. -/
def EqFlatNecessary : Prop :=
  (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (ρ μ σ τ : Fin 4), B43 (fun _ => G) y ρ μ σ τ = 0) ∧
  (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt), ContDiff ℝ 3 e →
    ContDiff ℝ 3 e.symm → (∀ μ ν, G μ ν = G ν μ) → G.det ≠ 0 → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) G)) →
    ∀ (w : Pt) (ρ μ σ τ : Fin 4), B43 g' w ρ μ σ τ = 0) ∧
  (∀ g' : Pt → Matrix (Fin 4) (Fin 4) ℝ, (∀ z, g' (bend z) = Matrix.of (cov2 (jac bend z) (flatMetric z))) →
    ∃ w, g' w ≠ g' 0) ∧
  ∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (g' : Pt → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ z, g' (dil2 z) = Matrix.of (cov2 (jac dil2 z) G)) → ∀ w, g' w = (1 / 4 : ℝ) • G

/-- (44), p. 801, "Durch Verjüngung von (43) bezüglich der Indizes τ und ϱ erhält man den kovarianten Tensor zweiten
Ranges B_{μν} = R_{μν} + S_{μν}", with R_{μν}, S_{μν} as printed (S_{μν} with ∂² in its first term): for g_{μν} C² at
y, symmetric on an open set U containing y and g < 0 at y. -/
def Eq44 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) → (g y).det < 0 →
  ∀ μ ν, B44 g y μ ν = R44 g y μ ν + S44 g y μ ν

/-- p. 801, "den kovarianten Tensor zweiten Ranges" B_{μν}: under the hypotheses of `EqRiemTensor`, B_{μν} of g′ at
e(y) is the law (11) of B_{μν} of g at y. -/
def Eq44Tensor : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (y : Pt),
  ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) → (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) →
  ∀ μ ν, B44 g' (e y) μ ν = cov2 (jac e y) (Matrix.of (B44 g y)) μ ν

/-- p. 801, "Bemerkung über die Koordinatenwahl. … daß die Koordinatenwahl mit Vorteil so getroffen werden kann, daß
√−g = 1 wird. … Die ins Auge gefaßte Spezialisierung der Koordinatenwahl bringt nämlich das Verschwinden von S_{μν}
mit sich, so daß sich der Tensor B_{μν} auf R_{μν} reduziert": where √−g = 1 on an open set U containing y, S_{μν}
vanishes at y (no other hypothesis); if moreover g_{μν} is C² at y and symmetric on U, B_{μν} = R_{μν} at y. -/
def EqCoordChoice : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U → (∀ z ∈ U, sqrtg g z = 1) →
    ∀ μ ν, S44 g y μ ν = 0) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U → (∀ z ∈ U, sqrtg g z = 1) →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) →
    ∀ μ ν, B44 g y μ ν = R44 g y μ ν

end Einstein1916.Grundlage
