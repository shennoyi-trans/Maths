import certificates.ClauseSockets

namespace ElevenTwenty.SignedClauseRead
open SATRaw SATRows OriginalPorts ClauseSockets
set_option maxRecDepth 65536

def falsifying (g : Block) (j : Fin (width false g)) : Bool :=
  match g with
  | .clause _ lits => bad lits j
  | .wire .. => j.elim0

private def front (g : Block) : Fin (width false g) → Fin (width true g) :=
  match g with
  | .clause .. => id
  | .wire .. => fun j => j.elim0

def port (i : Gate) (j : Fin (width false (block i))) : Slot :=
  .inl (⟨i,front (block i) j⟩,false)

set_option maxHeartbeats 0 in
private theorem sockets : ∀ i j,RepairedForms.owner (port i j)=i.val ∧
    literal (port i j)=some (index false i j) ∧ sign (port i j)=falsifying (block i) j := by decide +kernel

set_option maxHeartbeats 0 in
private theorem onto : ∀ (i : Gate) (v : Slot),i.val<17 → RepairedForms.owner v=i.val →
    ∃ j,port i j=v := by decide +kernel

private def isClause : Block → Bool
  | .clause .. => true
  | .wire .. => false

set_option maxHeartbeats 0 in
private theorem gates : ∀ i : Gate,isClause (block i)=decide (i.val<17) := by decide +kernel

private theorem eval (g : Block) (y : Fin (width false g) → Bool) :
    accepts g y=true ↔ (isClause g=true → ∃ j,y j≠falsifying g j) := by
  cases g with
  | clause start lits => simp [valid_clause,isClause,falsifying]
  | wire => simp [accepts,isClause]

/-- A gate accepts precisely when its original signed clause has a true
    literal among the physical row bits sharing its owner. -/
theorem physical (i : Gate) (u : SATNetwork.Local) (z : SignWick.Row 4) :
    valid u i=true ↔ (i.val<17 → ∃ v : Slot,RepairedForms.owner v=i.val ∧
      (observation z u v).1≠sign v) := by
  unfold valid
  rw [eval,gates,decide_eq_true_eq]
  constructor
  · intro h hi
    obtain ⟨j,diff⟩ := h hi
    obtain ⟨own,lit,pol⟩ := sockets i j
    exact ⟨port i j,own,by rw [actual _ _ lit,pol]; exact diff⟩
  · intro h hi
    obtain ⟨v,own,diff⟩ := h hi
    obtain ⟨j,rfl⟩ := onto i v hi own
    obtain ⟨_,lit,pol⟩ := sockets i j
    rw [actual _ _ lit,pol] at diff
    exact ⟨j,diff⟩

end ElevenTwenty.SignedClauseRead
#print axioms ElevenTwenty.SignedClauseRead.physical
