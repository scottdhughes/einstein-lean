import EinsteinFormal.Schwarzschild1916.Defs61
import EinsteinFormal.Core.Interop

/-!
# Statements: the field of a mass point cannot be transformed away (p. 803), leg 30b

A. Einstein, *Die Grundlage der allgemeinen Relativitätstheorie*, Annalen der Physik 49 (1916), 769–822; § 14, p. 803.
Added after the comparison with the print. Leg 30 states the sentence's conclusion with a plane wave in place of the
mass point.

`EqMassPoint803` applies the sentence to the Schwarzschild field `gSchw` of leg 61, in the coordinates r, ϑ, φ, t. The
exterior of a positive mass is α > 0, r > α. The domain `schwChart` also allows negative α, negative r and 0 < r < α;
it asks only r ≠ 0, r ≠ α and sin ϑ ≠ 0. The paper's own first approximation (70) is not used, and that a mass point
produces this field is not formalized.
-/

namespace Einstein1916.Grundlage

open Matrix EinsteinFormal.Core Einstein1916.Schwarzschild

/-- p. 803, "Denn es ist klar, daß z. B. das von einem Massenpunkte in seiner Umgebung erzeugte Gravitationsfeld
sicherlich durch keine Wahl des Koordinatensystems „wegtransformiert“, d. h. auf den Fall konstanter g_{μν}
transformiert werden kann", for the exact Schwarzschild field (`gSchw` of leg 61) with any real α ≠ 0: if x = φ(x′) is
C³ on an open set V, with a Jacobian of nonzero determinant and values in `schwChart α` at every point of V, and the
transformed g_{μν} are constant on V, then V is empty. -/
def EqMassPoint803 : Prop :=
  ∀ (α : ℝ) (φ : Point 4 → Point 4) (V : Set (Point 4)) (G : Matrix (Fin 4) (Fin 4) ℝ), α ≠ 0 → IsOpen V →
    (∀ y ∈ V, schwChart α (φ y)) → (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) →
    (∀ y ∈ V, (coordJac φ y).det ≠ 0) →
    (∀ y ∈ V, (coordJac φ y).transpose * gSchw α (φ y) * coordJac φ y = G) → V = ∅

end Einstein1916.Grundlage
