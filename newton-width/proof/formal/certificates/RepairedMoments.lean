import certificates.RepairedRoot
import certificates.StockObservables
import certificates.GuardedPorts

namespace ElevenTwenty.RepairedMoments
open PacketColumns MatchedAssignments LeftPackets CoreStockLabels RepairedRoot
open scoped Classical

variable {f k t : ℕ}
local notation "code" => RepairedForms.codec
local notation "geom" => RootDigits.decomp f k (t+8)
local notation "verts" => loc f (k+(t+8))

/-- One inventory serves every list of modes, including lists in different
    packets. All old columns and the residual pairing use the same shuffle. -/
theorem delivered (shuffle : InstalledRoot.Shuffle code f k t)
    {S F : Type} [CommRing S] [Field F]
    (φ : StrongRows.localRat →+* S) (res : S →+* F) (embed : SignWick.Bit →+* F)
    (reg : Function.Injective (fun z : S => 16*z)) :
    let seat := InstalledRoot.seat (f:=f) (k:=k) (t:=t) code geom shuffle
    let w := win (f:=f) (k:=k) (t:=t) code
    let placement := installation (f:=f) (k:=k) (t:=t) shuffle
    let tiles := graphPackets (LegalSeats.tag (U:=RootPlacement.UpperData f (t+8)) (k:=k)
      (PacketRecords.row code) (PacketRecords.col code))
    Exact f k (t+8) placement ∧
      Function.Injective (GuardedPorts.rowPort code geom shuffle) ∧
      (∀ (side : Bool) (v : verts) (s r : OriginalPorts.Slot),
        RepairedForms.owner s=RepairedForms.owner r →
        (GuardedPorts.rowPort code geom shuffle ((side,v),OriginalPorts.labels s)).2.1=
        (GuardedPorts.rowPort code geom shuffle ((side,v),OriginalPorts.labels r)).2.1) ∧
      tiles.card*K k=2^(6*(k+(t+8))+(f+13*(k+(t+8))))*3 ∧
      ∃ full : ∀ q∈tiles,pure seat q, ∀ {U : Type} [Fintype U]
        (idle : (PhysicalStock.Ends (t:=t) seat w ⊕ StockInstallation.Remaining placement → SignWick.Bit) →
                (Gadget verts → CompletedWindow.RowState) → U → S)
        (n : ℕ) (pack : Fin n → tiles) (deg : Fin n → Fin (K k)),
        CompletedWindow.Formula seat w (fit (f:=f) (k:=k) (t:=t) code)
          (move f (k+(t+8))) φ (StockInstallation.residual placement) idle tiles full res embed pack deg := by
  let h := RootPlacement.newton (f:=f) (k:=k) (t:=t) (PacketRecords.row code) (PacketRecords.col code)
    (InstalledRoot.flip code) (InstalledRoot.flip_inv code) (InstalledRoot.flip_row code) (InstalledRoot.flip_col code)
    φ res embed shuffle reg
  refine ⟨count shuffle,GuardedPorts.distinct code geom shuffle,
    (fun side v s r same => GuardedPorts.shared geom s r side v shuffle same),h.1,?_,?_⟩
  · exact graph_pure (InstalledRoot.seat (f:=f) (k:=k) (t:=t) code geom shuffle)
      (LegalSeats.tag (U:=RootPlacement.UpperData f (t+8)) (k:=k) (PacketRecords.row code) (PacketRecords.col code))
      (installed_roles (InstalledRoot.src (f:=f) (k:=k) (t:=t) code geom) (dest (f:=f) (k:=k) (t:=t) code)
        (InstalledRoot.perm (f:=f) (k:=k) (t:=t) code geom shuffle) (fun z : Key k (t+8) => z.1.1)
        (LegalSeats.tag (U:=RootPlacement.UpperData f (t+8)) (k:=k) (PacketRecords.row code) (PacketRecords.col code))
        (fun _ => rfl) (fun _ => rfl))
  · intro U inst idle n pack deg
    exact CompletedWindow.lift_moment _ _ _ _ _ _ idle _ _ res embed pack deg (h.2 n pack deg)

end ElevenTwenty.RepairedMoments
#print axioms ElevenTwenty.RepairedMoments.delivered
