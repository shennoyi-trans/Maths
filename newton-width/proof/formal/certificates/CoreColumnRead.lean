import certificates.DirectWindow

namespace ElevenTwenty.CoreColumnRead
open MatchedAssignments PacketColumns SignWick PhysicalSource PhysicalAssembly DirectWindow
open SATNetwork SATRaw OriginalPorts PhysicalCoordinates
open scoped Classical
set_option maxRecDepth 8192

variable {V Q S : Type} [CommRing S] {k t : ℕ}
  (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row w s<256*R k t) (M : Fin 3 → Equiv.Perm V)
  (a : Noninternal V (Free (t:=t) seat w) → Bit) (u : Gadget V → Local)

noncomputable def valAt (j : Address Q k t) : S :=
  value (fun _ (v : Local) i => indicator (v.2.1 i))
    (fun e => indicator (decide (a e=1))) u (read seat w fits M j)

private theorem port_internal (z : Position true) (b : Bool) :
    labels (.inl (z,b))=roles (.inl (index true z.1 z.2,b)) := rfl

private theorem port_boundary (i : Fin 4) :
    labels (.inr i)=roles (.inr (finSuccEquiv' (3:Fin 4) i)) := by
  change finSumFinEquiv (.inr i : Fin 136 ⊕ Fin 4)=
    finSumFinEquiv (.inr ((finSuccEquiv' (3:Fin 4)).symm (finSuccEquiv' (3:Fin 4) i)))
  rw [Equiv.symm_apply_apply]

theorem core (p : Gadget V × Fin 140) :
    valAt (S:=S) seat w fits M a u (inventory seat w fits (.inl p)) =
      indicator (obs seat w M a u p).2 := by
  obtain ⟨g,p⟩ := p
  obtain ⟨z,rfl⟩ := labels.surjective p
  change valAt seat w fits M a u (inventory seat w fits (.inl (g,labels z))) =
    indicator (observed (fun i => a (boundary M g i)) (u g) (labels z)).2
  unfold observed; rw [Equiv.symm_apply_apply]
  cases z with
  | inl z =>
    obtain ⟨⟨i,j⟩,b⟩ := z
    unfold valAt
    rw [port_internal,read_internal]
    rfl
  | inr i =>
    unfold valAt
    rw [port_boundary]
    change _ = indicator (decide (a (boundary M g i)=1))
    unfold boundary
    cases h : finSuccEquiv' (3:Fin 4) i with
    | none => rw [read_fourth]; rfl
    | some r =>
      obtain ⟨side,v⟩ := g
      cases side with
      | false =>
        have endAt := read_graph seat w fits M v r false
        simp only [Bool.false_eq_true,ite_false] at endAt
        rw [endAt]
        rfl
      | true =>
        have endAt := read_graph seat w fits M ((M r).symm v) r true
        simp only [ite_true,Equiv.apply_symm_apply] at endAt
        rw [endAt]
        rfl

end ElevenTwenty.CoreColumnRead
#print axioms ElevenTwenty.CoreColumnRead.core
