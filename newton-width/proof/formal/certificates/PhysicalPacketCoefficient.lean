import certificates.PacketCoefficient
import certificates.LocalKernelRead
import certificates.PhysicalStock

namespace ElevenTwenty.PhysicalPacketCoefficient
open PacketColumns MatchedAssignments PhysicalCoordinates DirectWindow CompletedWindow SignWick
open Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {V Q S : Type} [Fintype V] [DecidableEq V] [Fintype Q] [CommRing S] {k t : ℕ}
  (seat : Seats (Gadget V) Q k) (w : Q → ℕ)
  (fits : ∀ s : Q × Fin (K k),row w s<256*R k t) (M : Fin 3 → Equiv.Perm V) (φ : StrongRows.localRat →+* S)
local notation "F" => Free (t:=t) seat w
variable {U D E T J : Type} [Fintype U] [Fintype D] [Fintype E] [Fintype T] [Fintype J]
  (residual : D × Bool ≃ E)
  (idle : (PhysicalStock.Ends (t:=t) seat w ⊕ E → Bit) → (Gadget V → RowState) → U → S)
  (incoming : (Column V (Background (t:=t) seat w) → Bit) → (Gadget V → RowState) → (Gadget V × Fin 140) → T → S)
  (idleIn : (PhysicalStock.Ends (t:=t) seat w ⊕ E → Bit) → (Gadget V → RowState) → U → T → S)
  (source : (Noninternal V (Free (t:=t) seat w) → Bit) → J → S)

theorem original_zero (powers : J → ℕ) :
  PacketCoefficient.value (C:=Column V (Background (t:=t) seat w)) (E:=PhysicalStock.Ends (t:=t) seat w) (D:=D) (K:=E)
    (H:=Gadget V → RowState) (U:=U) (V:=Gadget V × Fin 140) (T:=T) (J:=J) (R:=S)
    (wiring seat w fits M) residual
    (fun v h => accepted (S:=S) ((mixed V F (v,h)).2))
    (fun v h p => let au := mixed V F (v,h); (obs seat w M au.1 au.2 p).1)
    (fun v h p => let au := mixed V F (v,h); ∑ j,LocalKernelRead.physical seat w fits M φ au.1 au.2 p j)
    incoming idle idleIn (fun v => source (fun j => v (.inr j))) 0 powers =
      moment seat w fits M φ residual idle (fun v => ∏ j,(source v j)^(powers j)) := by
  rw [PacketCoefficient.zero_target]
  unfold moment
  apply congrArg (fun q => UnaryCompletion.raw (wiring seat w fits M) residual q idle)
  funext v h
  simp only [LocalKernelRead.sum_row,active]
  exact mul_assoc _ _ _

end ElevenTwenty.PhysicalPacketCoefficient
#print axioms ElevenTwenty.PhysicalPacketCoefficient.original_zero
