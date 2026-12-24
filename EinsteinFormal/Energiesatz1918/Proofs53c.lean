import EinsteinFormal.Energiesatz1918.Statements53c
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Proof of the statement of leg 53c

The image would be compact, open and not empty, hence all of ℝ³, which is not compact.
-/

namespace Einstein1918.Energiesatz

theorem eqNoChart452 : EqNoChart452 := by
  rintro R hR f ⟨hc, ho⟩
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) R) :=
    (NormedSpace.sphere_nonempty.mpr hR.le).to_subtype
  have hK : IsCompact (Set.range f) := isCompact_range hc
  have hu : Set.range f = Set.univ :=
    IsClopen.eq_univ ⟨hK.isClosed, ho.isOpen_range⟩ (Set.range_nonempty f)
  rw [hu] at hK
  exact noncompact_univ (Fin 3 → ℝ) hK

end Einstein1918.Energiesatz
