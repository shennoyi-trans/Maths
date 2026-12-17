import certificates.ColumnMarginal

namespace ElevenTwenty.PhysicalSource
open PacketColumns MatchedAssignments SignWick StrongRows
variable {V Q : Type} {k t : ℕ}
variable (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k), row w s < 256*R k t)
  (matchEdge : Fin 3 → Equiv.Perm V)

/-- Decode every use of a weak source in a packet by its original column. -/
noncomputable def read (j : Address Q k t) : Column V (Background (t:=t) seat w) :=
  ((wiring seat w fits matchEdge).symm (.inl j)).1

theorem read_off (p : Gadget V × Fin 140) (i : Fin 255) :
    read seat w fits matchEdge (inventory seat w fits (.inr (.inl (p,i)))) =
      .inr (.inr (.inr (.inl (p,i)))) := by
  let j : Idle V (Background (t:=t) seat w) := .inr (.inl (p,i))
  exact congrArg (fun x => ((wiring seat w fits matchEdge).symm x).1)
    (same_slot seat w fits matchEdge j).1.symm |>.trans
      (congrArg Prod.fst ((wiring seat w fits matchEdge).symm_apply_apply _))

theorem read_free (j : Free (t:=t) seat w) :
    read seat w fits matchEdge j.val = .inr (.inr (.inr (.inr j))) := by
  let c : Idle V (Background (t:=t) seat w) := .inr (.inr j)
  exact congrArg (fun x => ((wiring seat w fits matchEdge).symm x).1)
    (same_slot seat w fits matchEdge c).1.symm |>.trans
      (congrArg Prod.fst ((wiring seat w fits matchEdge).symm_apply_apply _))

theorem read_internal (g : Gadget V) (i : Fin 68) (b : Bool) :
    read seat w fits matchEdge (inventory seat w fits (.inl (g,roles (.inl (i,b))))) =
      .inl (g,i) := by
  exact congrArg Prod.fst ((wiring seat w fits matchEdge).symm_apply_apply (.inl (g,i),b))

theorem read_graph (v : V) (i : Fin 3) (b : Bool) :
    let g : Gadget V := (b,if b then matchEdge i v else v)
    read seat w fits matchEdge (inventory seat w fits (.inl (g,roles (.inr (some i))))) =
      .inr (.inl (v,i)) := by
  cases b
  · exact congrArg Prod.fst ((wiring seat w fits matchEdge).symm_apply_apply (.inr (.inl (v,i)),false))
  · exact congrArg Prod.fst ((wiring seat w fits matchEdge).symm_apply_apply (.inr (.inl (v,i)),true))

theorem read_fourth (g : Gadget V) :
    read seat w fits matchEdge (inventory seat w fits (.inl (g,roles (.inr none)))) =
      .inr (.inr (.inl g)) := by
  exact congrArg Prod.fst ((wiring seat w fits matchEdge).symm_apply_apply (.inr (.inr (.inl g)),false))

private theorem addr_mod (p : Gadget V × Fin 140) (b : Fin 256) :
    (address (t:=t) seat w p b).2.val % R k t = row w (seat p) % R k t := by
  change (row w (seat p)%R k t + R k t*b.val)%R k t = _
  simp

theorem free_iff (j : Address Q k t) :
    (j ∉ Set.range (fun x : (Gadget V × Fin 140) × Fin 256 => address seat w x.1 x.2)) ↔
    ∀ p, (seat p).1=j.1 → j.2.val%R k t ≠ row w (seat p)%R k t := by
  constructor
  · intro free p same eq
    let div := finProdFinEquiv.symm j.2
    apply free
    refine ⟨(p,div.1),Prod.ext same ?_⟩
    apply finProdFinEquiv.symm.injective
    change finProdFinEquiv.symm (finProdFinEquiv (div.1,residue w (seat p)))=div
    rw [Equiv.symm_apply_apply]
    exact Prod.ext rfl (Fin.ext eq.symm)
  · rintro h ⟨⟨p,b⟩,rfl⟩
    exact h p rfl (addr_mod seat w p b)

open scoped Classical in
/-- The gain is read off the actual source address. Its complement branch
    uses the generic valuation ten, while any occupied band of another seat
    of the same packet gains the extra t bits. -/
theorem source_divisor {S : Type} [CommRing S] (φ : localRat →+* S)
    (p : Gadget V × Fin 140) (j : Address Q k t) (same : (seat p).1=j.1)
    (weak : j.2.val%R k t ≠ row w (seat p)%R k t) :
    (2:S)^(if j ∈ Set.range (fun x : (Gadget V × Fin 140) × Fin 256 =>
        address seat w x.1 x.2) then 10+t else 10) ∣
      φ (WeakCauchy.coefficient (k+1+t) (row w (seat p)) j.2.val weak) := by
  apply WeakWindows.coefficient_divides
  split
  · rename_i h
    obtain ⟨⟨p',b⟩,rfl⟩ := h
    change (seat p).1=(seat p').1 at same
    have atSource := addr_mod (t:=t) seat w p' b
    have ne : (seat p).2 ≠ (seat p').2 := by
      intro bad
      rw [show seat p = seat p' from Prod.ext same bad] at weak
      exact weak atSource
    apply WeakWindows.owned_coeff k t (w (seat p).1) _ (seat p).2 (seat p').2 ne
    change _ = WeakWindows.row k (w (seat p).1) (seat p').2 % _
    rw [same]
    exact atSource
  · exact CauchyReference.weak_coeff _ _ _ weak

end ElevenTwenty.PhysicalSource
#print axioms ElevenTwenty.PhysicalSource.read_off
#print axioms ElevenTwenty.PhysicalSource.read_free
#print axioms ElevenTwenty.PhysicalSource.read_internal
#print axioms ElevenTwenty.PhysicalSource.read_graph
#print axioms ElevenTwenty.PhysicalSource.read_fourth
#print axioms ElevenTwenty.PhysicalSource.free_iff
#print axioms ElevenTwenty.PhysicalSource.source_divisor
