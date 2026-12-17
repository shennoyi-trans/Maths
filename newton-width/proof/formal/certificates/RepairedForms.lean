import certificates.RepairedCatalogue
import certificates.PacketRecords

namespace ElevenTwenty.RepairedForms
open RootDigits PacketRecords BinaryLabelBasis MatchedAssignments
open LegalSeats (Tag)
open scoped Classical

def toWord : Label ≃ W where
  toFun x := @BitVec.ofFin 6 x
  invFun x := x.toFin
  left_inv x := BitVec.toFin_ofFin (w:=6) x
  right_inv x := BitVec.ofFin_toFin x
def digits := Equiv.prodCongr toWord (Equiv.prodCongr toWord toWord)
noncomputable def codec : Codec := fun p =>
  (digits.trans (Equiv.ofBijective (RepairedCatalogue.forward p.2.val) (RepairedCatalogue.permutes p.2))).trans
    (digits.symm.trans (Equiv.prodAssoc Label Label Label).symm)

theorem row_value (p : Tag) (x : Seed) : PacketRecords.row codec p x=
    (form (RepairedCatalogue.decode RepairedCatalogue.rows[RepairedCatalogue.rowIndex[p.2.val]!]!) (digits x)).toFin := rfl
theorem col_value (p : Tag) (x : Seed) : col codec p x=
    (RepairedCatalogue.column (RepairedCatalogue.colIndex p.2.val) (digits x)).toFin := rfl

private theorem index_inside (i : Fin 68) (b : Bool) :
    RepairedCatalogue.colIndex (roles (.inl (i,b))).val=i.val := by
  rw [role_internal]
  unfold RepairedCatalogue.colIndex
  have := i.isLt
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split <;> omega

theorem inside (s : Bool) (i : Fin 68) (x : Seed) :
    col codec (s,roles (.inl (i,true))) x=col codec (s,roles (.inl (i,false))) x := by
  simp only [col_value,index_inside]

theorem boundary (s : Bool) (r : Fin 3) (x : Seed) :
    col codec (s,roles (.inr (some r))) x=![x.1,x.2.1,x.2.2] r := by
  rw [col_value,role_graph]
  fin_cases r <;> rfl

/-- Row owners in the original port enumeration, including equality-tree
    endpoints, indexed after the seventeen clause rows. -/
def owner : OriginalPorts.Slot → ℕ
  | .inl (⟨g,j⟩,b) =>
      match SATRaw.block g with
      | .clause start _ => if b then 17+PhysicalWalsh.occurrenceNode (start+j.val) else g.val
      | .wire _ left right => 17+(if b then right else left)
  | .inr i => let v := i.val+1; 17+PhysicalWalsh.node v (PhysicalWalsh.nclauses v)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem row_owners : ∀ s : OriginalPorts.Slot,RepairedCatalogue.rowIndex[(OriginalPorts.labels s).val]! = owner s := by
  decide +kernel

theorem shared_row (side side' : Bool) (s t : OriginalPorts.Slot) (x : Seed) (h : owner s=owner t) :
    PacketRecords.row codec (side,OriginalPorts.labels s) x=PacketRecords.row codec (side',OriginalPorts.labels t) x := by
  simp only [row_value,row_owners,h]

end ElevenTwenty.RepairedForms
#print axioms ElevenTwenty.RepairedForms.codec
#print axioms ElevenTwenty.RepairedForms.inside
#print axioms ElevenTwenty.RepairedForms.boundary
#print axioms ElevenTwenty.RepairedForms.row_owners
#print axioms ElevenTwenty.RepairedForms.shared_row
