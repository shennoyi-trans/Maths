import certificates.SignedClauseRead

namespace ElevenTwenty.ActualRowStates
open OriginalPorts PhysicalWalsh WalshEliminate ClauseSockets SATNetwork
set_option maxRecDepth 65536

abbrev Address := Fin order.length ⊕ Fin 46

set_option maxHeartbeats 0 in
private theorem listed : ∀ v : Slot,17≤RepairedForms.owner v → RepairedForms.owner v-17∈order := by decide +kernel

private theorem variable_owner (v : Slot) (h : literal v=none) : 17≤RepairedForms.owner v := by
  have tag := front v
  rw [h] at tag
  by_contra! low
  simp [low] at tag

def address (v : Slot) : Address :=
  match h : literal v with
  | some i => .inr i
  | none => .inl ⟨order.idxOf (RepairedForms.owner v-17),List.idxOf_lt_length_of_mem (listed v (variable_owner v h))⟩

set_option maxHeartbeats 0 in
private theorem onto : ∀ i : Address,∃ v,address v=i := by decide +kernel

set_option maxHeartbeats 0 in
private theorem same : ∀ v w : Slot,address v=address w ↔
    v=w ∨ (17≤RepairedForms.owner v ∧ RepairedForms.owner v=RepairedForms.owner w) := by decide +kernel

abbrev Consistent := {x : Slot → Bool // ∀ v w,17≤RepairedForms.owner v →
  RepairedForms.owner v=RepairedForms.owner w → x v=x w}

noncomputable def states : (Address → Bool) ≃ Consistent where
  toFun x := ⟨x ∘ address,fun v w h eq => congrArg x ((same v w).mpr (.inr ⟨h,eq⟩))⟩
  invFun x j := x.val (onto j).choose
  left_inv x := funext (fun j => congrArg x (onto j).choose_spec)
  right_inv x := by
    apply Subtype.ext
    funext v
    obtain eq|⟨h,eq⟩ := (same _ _).mp (onto (address v)).choose_spec
    · exact congrArg x.val eq
    · exact x.property _ _ h eq

/-- Pointwise multiplicity-one parameterization of all physical row-port
    assignments respecting equality owners. Literal bits are independent. -/
theorem reads (u : Local) (z : SignWick.Row 4) (v : Slot) :
    (observation z u v).1=(states (Sum.elim u.1 u.2.2)).val v := by
  change _ = Sum.elim u.1 u.2.2 (address v)
  unfold address
  split
  next i h => exact actual v i h z u
  next h =>
    have high := variable_owner v h
    have node := OwnerObservation.owner_code v
    rw [ite_eq_right (by omega)] at node
    rw [OwnerObservation.row_bit _ _ node]
    exact fill_at _ _ _ _ (listed v high)

end ElevenTwenty.ActualRowStates
#print axioms ElevenTwenty.ActualRowStates.states
#print axioms ElevenTwenty.ActualRowStates.reads
