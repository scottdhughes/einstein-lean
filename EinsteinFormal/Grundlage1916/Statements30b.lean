import EinsteinFormal.Schwarzschild1916.Defs61
import EinsteinFormal.Core.Interop

/-!
# Statements: the field of a mass point cannot be transformed away (p. 803), leg 30b

A. Einstein, *Die Grundlage der allgemeinen Relativitätstheorie*, Annalen der Physik 49 (1916), 769–822; § 14, p. 803.
Added after the comparison with the print. Leg 30 states the sentence's conclusion with a plane wave in place of the
mass point.

`EqMassPoint803`: the sentence for Schwarzschild's exterior field, in the coordinates r, ϑ, φ, t of leg 61. The
paper's own field of a mass point, (70), is a first approximation and is not used here. That this field is the one a
mass point produces is not formalized. -/

namespace Einstein1916.Grundlage

open Matrix EinsteinFormal.Core Einstein1916.Schwarzschild

/-- p. 803, "Denn es ist klar, daß z. B. das von einem Massenpunkte in seiner Umgebung erzeugte Gravitationsfeld
sicherlich durch keine Wahl des Koordinatensystems „wegtransformiert“, d. h. auf den Fall konstanter g_{μν}
transformiert werden kann", for Schwarzschild's exact exterior field (`gSchw` of leg 61) with α ≠ 0: no C³ change of
coordinates x = φ(x′) on an open set V, with a Jacobian of nonzero determinant and values where the field is regular
(`schwChart`), makes the g_{μν} constant on V, unless V is empty. -/
def EqMassPoint803 : Prop :=
  ∀ (α : ℝ) (φ : Point 4 → Point 4) (V : Set (Point 4)) (G : Matrix (Fin 4) (Fin 4) ℝ), α ≠ 0 → IsOpen V →
    (∀ y ∈ V, schwChart α (φ y)) → (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) →
    (∀ y ∈ V, (coordJac φ y).det ≠ 0) →
    (∀ y ∈ V, (coordJac φ y).transpose * gSchw α (φ y) * coordJac φ y = G) → V = ∅

end Einstein1916.Grundlage
