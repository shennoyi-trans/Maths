import certificates.OwnerObservation

namespace ElevenTwenty.ClauseSockets
open PhysicalWalsh SATRows SATRaw OriginalPorts WalshEliminate SATNetwork
set_option maxRecDepth 65536

private def socket (g : Block) (i : Fin (width true g)) (side : Bool) : Option (Fin (width false g)) :=
  match g with
  | .clause .. => if side then none else some i
  | .wire .. => none

private def badBit (g : Block) (i : Fin (width false g)) : Bool :=
  match g with
  | .clause _ lits => bad lits i
  | .wire .. => i.elim0

def literal : OriginalPorts.Slot → Option (Fin 46)
  | .inl (⟨g,j⟩,b) => (socket (block g) j b).map (index false g)
  | .inr _ => none

def sign : OriginalPorts.Slot → Bool
  | .inl (⟨g,j⟩,b) => ((socket (block g) j b).map (badBit (block g))).getD false
  | .inr _ => false

set_option maxHeartbeats 0 in
theorem front : ∀ s : OriginalPorts.Slot,(literal s).isSome=decide (RepairedForms.owner s<17) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem count_once : ∀ j : Fin 46,(Finset.univ.filter (fun s => literal s=some j)).card=1 := by decide +kernel

theorem once (j : Fin 46) : ∃! s : OriginalPorts.Slot,literal s=some j := by
  obtain ⟨v,h⟩ := Finset.card_eq_one.mp (count_once j)
  have iff (s : OriginalPorts.Slot) : literal s=some j ↔ s=v := by
    simpa using Finset.ext_iff.mp h s
  exact ⟨v,(iff v).mpr rfl,fun s hs => (iff s).mp hs⟩

private theorem bit_read (g : Block) (word : ℕ) (y : Fin (width false g) → Bool) (i : Fin (width true g))
    (side : Bool) (j : Fin (width false g)) (eq : socket g i side=some j) :
    rowBit g word y i side=y j := by
  cases g with
  | wire => simp [socket] at eq
  | clause start lits => cases side <;> simp [socket] at eq; subst j; rfl

theorem actual (s : OriginalPorts.Slot) (i : Fin 46) (hi : literal s=some i) (z : SignWick.Row 4) (u : Local) :
    (observation z u s).1=u.2.2 i := by
  rcases s with ⟨⟨g,j⟩,b⟩|i
  · change (socket (block g) j b).map (index false g)=_ at hi
    obtain ⟨v,hv,hj⟩ := Option.map_eq_some_iff.mp hi
    subst i
    exact bit_read (block g) _ _ j b v hv
  · contradiction

theorem valid_clause (start : ℕ) (lits : List ℤ) (y : Fin lits.length → Bool) :
    accepts (.clause start lits) y=decide (∃ j,y j≠bad lits j) := by
  simp [accepts,funext_iff]

end ElevenTwenty.ClauseSockets
#print axioms ElevenTwenty.ClauseSockets.once
#print axioms ElevenTwenty.ClauseSockets.actual
#print axioms ElevenTwenty.ClauseSockets.valid_clause
