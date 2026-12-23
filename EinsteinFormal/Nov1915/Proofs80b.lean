import EinsteinFormal.Nov1915.Proofs80
import EinsteinFormal.Nov1915.Statements80b

/-!
# Proofs of the statements of leg 80b (11 November 1915)

Proves `EinsteinFormal.Nov1915.Statements80b` with the transformation law `ricci_tlaw` of leg 80.
-/

namespace Einstein1915.Nov11

open Einstein1915.Nov4

theorem covG800 : CovG800 := by
  intro U V g φ hU hV hm hφ hJ hg hs hd y hy
  have hG := ricci_tlaw hU hV hm hφ hJ hg hs hd hy
  exact ⟨hG, fun κ T T' hT => fieldEq_iff (hJ y hy) κ hG hT⟩

end Einstein1915.Nov11
