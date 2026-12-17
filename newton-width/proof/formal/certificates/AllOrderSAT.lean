import certificates.OriginalChildStatement
import certificates.LegalFamily

namespace ElevenTwenty.AllOrderSAT
open RootSizes RootBudget SourceCoefficientRing CompleteNewtonModes
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local irreducible] exponent repeatExponent precision ZMod Nat.pow

/-- The packetwise child of one legal signed CNF, in every Newton mode order,
    at the actual root schedule and the interpolation residue degree. -/
theorem lower_bound : OriginalChildStatement.Statement := by
  intro u l p hu hl _ a k t f M P
  have regime := RootCallRegime.schedule hu k
  have degree : 4*logBudget a≠0 := by unfold logBudget; omega
  obtain ⟨g,mon,deg,coeff,irr,s,stock,all⟩ :=
    LegalFamily.installed u (4*logBudget a) l p (by omega) degree (by omega)
  have counted : OriginalChildStatement.ports (RepairedRoot.installation s)=M := by
    have eq := stock.mass_eq
    unfold mass at eq
    change _=RootSizes.mass a f k
    unfold RootSizes.mass
    exact stock.ends.trans eq
  refine ⟨regime,g,mon,deg,coeff,irr,s,counted,stock.labels,stock.literals,stock.sides,?_⟩
  intro n d order A reads
  have represented : PhysicalArrayWidth.dimension s (AdjoinRoot.of (integral g)) a l P order ≤ d :=
    LeastRecurrence.minimal _ _ ⟨A,reads⟩
  exact (all order).trans (Nat.cast_le.mpr represented)

end ElevenTwenty.AllOrderSAT
#print axioms ElevenTwenty.AllOrderSAT.lower_bound
