import certificates.GuardedPorts

namespace ElevenTwenty.ChildRowStock
open MatchedAssignments StockAddress GuardedPorts
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Group (f k t : ℕ) := {p : State f k (t+8) // p.2.1 0=63}
variable {f k t : ℕ} (s : InstalledRoot.Shuffle RepairedForms.codec f k t)
local notation "V" => RepairedRoot.loc f (k+(t+8))
local notation "d" => RootDigits.decomp f k (t+8)

noncomputable def core : Gadget V × OriginalPorts.Slot ↪ Group f k t where
  toFun x := ⟨incidence d s x,GuardedPorts.group RepairedForms.codec _⟩
  inj' := fun _ _ h => (incidence d s).injective (congrArg Subtype.val h)

abbrev Unary := {v : Group f k t // v ∉ Set.range (core s)}

noncomputable def partition :
    (Gadget V × (Σ j : Fin 49,{v : OriginalPorts.Slot // owner v=j})) ⊕ Unary s ≃ Group f k t :=
  (((Equiv.refl (Gadget V)).prodCongr (Equiv.sigmaFiberEquiv owner)).trans
    (Equiv.ofInjective (core s) (core s).injective)).sumCongr (Equiv.refl _) |>.trans (Equiv.Set.sumCompl _)

end ElevenTwenty.ChildRowStock
#print axioms ElevenTwenty.ChildRowStock.partition
