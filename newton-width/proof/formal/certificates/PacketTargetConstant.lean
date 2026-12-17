import certificates.WeakExpansion
import Mathlib.Algebra.MvPolynomial.Basic

namespace ElevenTwenty.PacketTargetConstant
open MvPolynomial
variable {R J H : Type} [CommRing R] [Fintype J] [Fintype H]

noncomputable def row (base : R) (w : J → R) : MvPolynomial J R :=
  C base+∑ j,C (w j)*X j

/-- Extracting zero at every targeted Newton variable retains exactly the
    local row channels, with each physical row bit held fixed. -/
theorem packet (y : H → Bool) (base : H → R) (w : H → J → R) :
    (∏ h,WeakExpansion.channel (y h) (row (base h) (w h))).coeff 0 =
      ∏ h,WeakExpansion.channel (y h) (base h) := by
  change constantCoeff _=_
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro h _
  cases hi : y h <;> simp [WeakExpansion.channel,row]

end ElevenTwenty.PacketTargetConstant
#print axioms ElevenTwenty.PacketTargetConstant.packet
