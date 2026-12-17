import certificates.InstalledSourceForms
import certificates.PacketSlotNumbers
import certificates.FullRootKernel

namespace ElevenTwenty.StockRowKernel
open PacketColumns AmbientPackets OccupiedPacketNames CompleteNewtonModes
open scoped Classical
variable {f k t : ℕ}
local notation "N" => 256*R k t
local notation "L" => CauchyReference.size (k+1+t)

private theorem wlen (k t : ℕ) : 2^(k+(t+8)+2)=CauchyReference.size (k+1+t) := by
  unfold CauchyReference.size
  rw [show k+(t+8)+2=9+(k+1+t) by omega,pow_add]
  rfl

noncomputable def ordinal (s : ResidualPairs.Bits (k+(t+8)+2)) : Fin L :=
  finCongr (wlen k t) ((SlotExchange.word _).symm s)

theorem ordinal_of_bits (s : ResidualPairs.Bits (k+(t+8)+2)) (x : Fin L)
    (hs : ∀ i,s i=x.val.testBit i.val) : ordinal s=x := by
  apply (finCongr (wlen k t)).symm.injective
  change (finCongr (wlen k t)).symm ((finCongr (wlen k t)) _)=_
  rw [Equiv.symm_apply_apply]
  apply (SlotExchange.word _).injective
  rw [Equiv.apply_symm_apply]
  exact funext hs

noncomputable def idx (bit : Bool) (j : Fin N) : Fin L :=
  ⟨2*j.val+(if bit then 1 else 0),by have h := j.isLt; change _<512*R k t; cases bit <;> simp <;> omega⟩

theorem number (bit : Bool) (j : Fin N) : ordinal (position bit j)=idx bit j := by
  apply ordinal_of_bits
  intro i
  refine Fin.cases ?_ (fun z => ?_) i
  · cases bit <;> simp [position,idx,Nat.testBit_zero]
  · change slot j z.succ=_
    rw [PacketSlotNumbers.evenSlot]
    cases bit <;> simp [idx,Nat.testBit_succ,show (2*j.val+1)/2=j.val by omega]

noncomputable def name (row : Stock f k t) := (layout _ _ row).1
noncomputable def atRow (row : Stock f k t) : Fin L := ordinal (layout _ _ row).2
noncomputable def port (q : Name (f:=f) (k:=k) (t:=t)) (bit : Bool) (j : Fin N) : Stock f k t :=
  (layout _ _).symm (q,position bit j)

def columnGroup (q : Name (f:=f) (k:=k) (t:=t)) (bit : Bool) : Fin 64 :=
  if bit then (q.1 0).val.1.1 else (q.1 0).val.1.2

/-- The local part of the Cauchy row over all columns in the same packet
    whose complete first label puts them in the distinguished child. -/
noncomputable def localPart {S : Type} [CommRing S] (φ : StrongRows.localRat →+* S)
    (X : Stock f k t → S) (row : Stock f k t) : S :=
  ∑ b : Bool,if columnGroup (name row) b=63 then
    ∑ j : Fin N,φ (FullRootKernel.entry₂ _ (atRow row) (idx b j))*X (port (name row) b j) else 0

noncomputable def incoming (row : Stock f k t) (z : Mode f k t) : StrongRows.localRat :=
  let x := atRow row
  let y := (if z.2.1 then 1 else 0 : ℤ)
  if z.1.val=name row ∧ target z=63 then
    FullRootKernel.incoming (k+1+t) (L+((x.val:ℤ)-y)/2) z.2.2.val else 0

theorem port_group (q : Name (f:=f) (k:=k) (t:=t)) (b : Bool) (j : Fin N) :
    (port q b j).1 0=columnGroup q b := by
  change (AmbientPackets.unslot (q.1 0,position b j 0)).1.2=_
  cases b <;> rfl

theorem core {S : Type} [CommRing S] (φ : StrongRows.localRat →+* S) (X : Stock f k t → S)
    (l : Fin 32) (q : Pkt (f:=f) (k:=k) (t:=t) RepairedForms.codec) (h : Fin N) (odd : h.val%2=1) :
    let row := GuardedPorts.rows RepairedForms.codec (l,q,h)
    localPart φ X row=∑ j : Fin N,φ (FullRootKernel.entry₂ (k+1+t) (atRow row) (idx false j))*
      X (OccupiedPorts.tile RepairedForms.codec (l,q,j)) ∧
      (atRow row).val=2*h.val-1 := by
  intro row
  obtain ⟨eq,bits⟩ := PacketSlotNumbers.rowSlot RepairedForms.codec l q h odd
  have nm : name row=key RepairedForms.codec l q := eq
  constructor
  · unfold localPart
    rw [Fintype.sum_bool,nm,show columnGroup (key RepairedForms.codec l q) true=0 from rfl,
      show columnGroup (key RepairedForms.codec l q) false=63 from rfl]
    simp only [show (0:Fin 64)≠63 by decide,ite_false,ite_true,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    have pos : position false j=slot j := by funext i; exact Fin.cases rfl (fun _ => rfl) i
    unfold port
    rw [pos,←OccupiedPacketNames.address,Equiv.symm_apply_apply]
  · let x : Fin L := ⟨2*h.val-1,by have := h.isLt; change _<512*R k t; omega⟩
    exact congrArg Fin.val (ordinal_of_bits (layout _ _ row).2 x bits)

end ElevenTwenty.StockRowKernel
#print axioms ElevenTwenty.StockRowKernel.core
#print axioms ElevenTwenty.StockRowKernel.port_group
