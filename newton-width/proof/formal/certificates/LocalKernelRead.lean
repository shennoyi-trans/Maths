import certificates.CoreColumnRead
import certificates.RowSlotPartition

namespace ElevenTwenty.LocalKernelRead
open PacketColumns MatchedAssignments SATNetwork DirectWindow WeakRemainder StrongRows
open SignWick PhysicalCoordinates CoreColumnRead Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {V Q S : Type} [CommRing S] {k t : ℕ} (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row w s<256*R k t) (M : Fin 3 → Equiv.Perm V)
  (φ : localRat →+* S) (a : Noninternal V (Free (t:=t) seat w) → Bit) (u : Gadget V → Local)
  (p : Gadget V × Fin 140)

private abbrev pos := (⟨row w (seat p),fits (seat p)⟩ : Fin (256*R k t))
abbrev Codes := Option (Fin 255) ⊕ ↥(fullRows (t:=t) seat w p)

noncomputable def ordinal : Codes (t:=t) seat w p ≃ Fin (256*R k t) :=
  let h := pos seat w fits p
  let weak : ↥(fullRows (t:=t) seat w p) ≃ RowSlotPartition.Weak h :=
    Equiv.subtypeEquivRight (fun j => by simp [fullRows,h])
  (((finSuccEquiv' (band w fits (seat p))).symm).sumCongr weak).trans (RowSlotPartition.slots h)

noncomputable def coeff : Codes (t:=t) seat w p → localRat
  | .inl none => 3+4*CauchyReference.parameter (k+1+t)
  | .inl (some i) => 2*((3+4*CauchyReference.parameter (k+1+t))*halfWeight (band w fits (seat p)) i)
  | .inr j => WeakCauchy.coefficient (k+1+t) (row w (seat p)) j.val.val (fullWeak seat w p j)

theorem rational (c : Codes (t:=t) seat w p) :
    (coeff seat w fits p c).val=CauchyReference.entry (k+1+t) (row w (seat p)) (ordinal seat w fits p c).val := by
  rcases c with (_|i)|j
  · exact (RowSlotPartition.diagonal k t (pos seat w fits p)).symm
  · exact (background_coefficient seat w fits p i).symm
  · rfl

noncomputable def physical (j : Fin (256*R k t)) : S :=
  φ (coeff seat w fits p ((ordinal seat w fits p).symm j))*valAt seat w fits M a u ((seat p).1,j)

theorem sum_row :
    (∑ j,physical seat w fits M φ a u p j)=strong seat w fits M φ a u p+
      ∑ j ∈ fullRows (t:=t) seat w p,weightAt seat w (fullRows seat w) (fullWeak seat w) φ p j*
        bitAt seat w fits M a u p j := by
  rw [←(ordinal seat w fits p).sum_comp (physical seat w fits M φ a u p)]
  simp only [physical,Equiv.symm_apply_apply,Fintype.sum_sum_type,Fintype.sum_option]
  have diagonal : ((seat p).1,ordinal seat w fits p (.inl none))=inventory seat w fits (.inl p) := rfl
  rw [diagonal,core]
  unfold strong backgroundBias
  have same : port p.2.val=p.2 := Fin.ext (Nat.mod_eq_of_lt p.2.isLt)
  rw [same]
  congr 1
  · congr 1
    · cases (obs seat w M a u p).2 <;> simp [coeff,indicator]
    · apply sum_congr rfl
      intro i _
      have slot : ((seat p).1,ordinal seat w fits p (.inl (some i)))=inventory seat w fits (.inr (.inl (p,i))) := rfl
      rw [slot,valAt,PhysicalSource.read_off]
      simp only [PhysicalAssembly.value,indicator,decide_eq_true_eq]
      split <;> simp_all [coeff]
  · rw [←Finset.sum_coe_sort (fullRows (t:=t) seat w p)
      (fun j => weightAt seat w (fullRows seat w) (fullWeak seat w) φ p j*bitAt seat w fits M a u p j)]
    apply sum_congr rfl
    intro j _
    simp [weightAt,j.property,coeff,ordinal,RowSlotPartition.slots,bitAt,valAt]

end ElevenTwenty.LocalKernelRead
#print axioms ElevenTwenty.LocalKernelRead.rational
#print axioms ElevenTwenty.LocalKernelRead.sum_row
