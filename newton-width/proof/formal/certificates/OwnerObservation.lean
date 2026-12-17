import certificates.SATRootIncidence

namespace ElevenTwenty.OwnerObservation
open PhysicalWalsh SATRows SATRaw OriginalPorts WalshEliminate SATNetwork
set_option maxRecDepth 65536

/-- The bit of an encoded list reads its actual coordinate, including lists
    with repeated variable IDs. -/
private theorem bitAt (xs : List ℕ) (a : Assignment) (i : Fin xs.length) :
    (encode xs a).testBit i.val=a xs[i] := by
  induction xs with
  | nil => exact i.elim0
  | cons v xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases eq : a v <;> simp [encode,eq,Nat.testBit_zero]
    · change ((a v).toNat+2*encode xs a).testBit (j.val+1)=a xs[j]
      rw [Nat.testBit_succ,show ((a v).toNat+2*encode xs a)/2=encode xs a by cases a v <;> simp; omega]
      exact ih j

def nodeAt (g : Block) (i : Fin (width true g)) (side : Bool) : Option ℕ :=
  match g with
  | .clause start _ => if side then some (occurrenceNode (start+i.val)) else none
  | .wire _ l r => some (if side then r else l)

private theorem readNode (g : Block) (a : Assignment) (y : Fin (width false g) → Bool)
    (i : Fin (width true g)) (side : Bool) (v : ℕ) (eq : nodeAt g i side=some v) :
    rowBit g (encode (scope g) a) y i side=a v := by
  cases g with
  | clause start lits =>
    cases side
    · simp [nodeAt] at eq
    · simp [nodeAt] at eq
      subst v
      let p : Fin (scope (.clause start lits)).length := ⟨i.val,by simp [scope]⟩
      simpa [rowBit,scope,p] using bitAt (scope (.clause start lits)) a p
  | wire e l r =>
    cases side
    · simp [nodeAt] at eq; subst v
      simpa [rowBit,scope] using bitAt [l,r] a (0 : Fin 2)
    · simp [nodeAt] at eq; subst v
      simpa [rowBit,scope] using bitAt [l,r] a (1 : Fin 2)

def node : OriginalPorts.Slot → Option ℕ
  | .inl (⟨i,j⟩,b) => nodeAt (block i) j b
  | .inr i => some (BoundaryFourier.endpoint i)

set_option maxHeartbeats 0 in
theorem owner_code : ∀ z : OriginalPorts.Slot,node z=
    if RepairedForms.owner z<17 then none else some (RepairedForms.owner z-17) := by decide +kernel

theorem row_bit (s : OriginalPorts.Slot) (v : ℕ) (h : node s=some v) (z : SignWick.Row 4) (u : Local) :
    (observation z u s).1=fill order u.1 (fun _ => false) v := by
  rcases s with ⟨⟨i,j⟩,b⟩|i
  · exact readNode (block i) _ _ j b v h
  · exact congrArg (fill order u.1 (fun _ => false)) (Option.some.inj h)

theorem equality_row (s t : OriginalPorts.Slot) (above : 17≤RepairedForms.owner s)
    (same : RepairedForms.owner s=RepairedForms.owner t) (z : SignWick.Row 4) (u : Local) :
    (observation z u s).1=(observation z u t).1 := by
  have hs : node s=some (RepairedForms.owner s-17) := by rw [owner_code,ite_eq_right (by omega)]
  have ht : node t=some (RepairedForms.owner s-17) := by rw [owner_code,←same,ite_eq_right (by omega)]
  rw [row_bit _ _ hs,row_bit _ _ ht]

end ElevenTwenty.OwnerObservation
#print axioms ElevenTwenty.OwnerObservation.equality_row
