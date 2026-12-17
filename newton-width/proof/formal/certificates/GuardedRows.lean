import certificates.RepairedRoot

namespace ElevenTwenty.GuardedRows
open RootDigits PacketRecords PacketColumns SlotExchange MatchedAssignments CoreStockLabels
open scoped Classical
variable {f k t : ℕ} (e : Codec)

def first (p : Label × Label) (b : Bool) : Label := (OrderedStock.ordered p.1 p.2 b).1
noncomputable def readRow {h : ℕ} (z : Key k h) := full
  (fun i => first (z.1.2.2 i) (word k z.2 i))
  (fun i => first (z.1.2.1.1 i) (word h z.1.2.1.2 i))

/-- Row label read by the original tile at a binary address. -/
def atAddress {h : ℕ} (z : Key k h) (n : ℕ) : ResidualPairs.Word (k+h+2) :=
  Fin.cons (if n.testBit 0 then 63 else 0) (Fin.cons (if n.testBit 1 then 1 else 0)
    (Fin.append (fun i : Fin k => first (z.1.2.2 i) (n.testBit (i.val+2)))
      (fun i : Fin h => first (z.1.2.1.1 i) (n.testBit (k+i.val+2)))))

theorem core {h : ℕ} (z : Key k h) :
    atAddress z (4*(z.1.2.1.2.val*K k+z.2.val)+1)=readRow z := by
  let n := z.1.2.1.2.val*K k+z.2.val
  have lo : (4*n+1).testBit 0=true := by simp [Nat.testBit_zero]; omega
  have hi : (4*n+1).testBit 1=false := by
    rw [Nat.testBit_succ,show (4*n+1)/2=2*n by omega]
    simp [Nat.testBit_zero]
  unfold atAddress
  rw [lo,hi]
  apply congrArg (Fin.cons (α:=fun _ => Label) (63:Label))
  apply congrArg (Fin.cons (α:=fun _ => Label) (0:Label))
  apply congrArg₂ Fin.append
  · funext i
    rw [RootPlacement.address_bit _ _ (by decide : 1<4)]
    simp only [i.isLt,ite_true,word]
    rfl
  · funext i
    rw [RootPlacement.address_bit _ _ (by decide : 1<4)]
    simp
    rfl

private theorem source_first (p : LegalSeats.Tag) (x : Digit) :
    first (pair (PacketRecords.row e) (col e) p x) (orientation (PacketRecords.row e) (col e) p x)=
      PacketRecords.row e p x.1 := by
  have eq := congrArg Prod.fst (RootPlacement.decoded_pair (PacketRecords.row e) (col e) p x)
  cases hb : orientation (PacketRecords.row e) (col e) p x <;> simpa [first,OrderedStock.ordered,hb] using eq

variable {V : Type} (d : V ≃ RootPlacement.UpperData f (t+8) × (Fin k → Digit))
  (shuffle : InstalledRoot.Shuffle e f k t)

noncomputable def original (p : Gadget V × Fin 140) :=
  let z := dest e (InstalledRoot.seat (f:=f) (k:=k) (t:=t) e d shuffle p)
  atAddress z (4*(z.1.2.1.2.val*K k+z.2.val)+1)

theorem original_reads (p : Gadget V × Fin 140) :
    original e d shuffle p =
      full (fun i => PacketRecords.row e (p.1.1,p.2) ((d p.1.2).2 i).1)
           (fun j => PacketRecords.row e (p.1.1,p.2) ((d p.1.2).1.2 j).1) := by
  unfold original
  rw [core]
  have eq := seat_in_pool (InstalledRoot.src (f:=f) (k:=k) (t:=t) e d) (dest e)
    (InstalledRoot.perm e d shuffle) p
  apply (congrArg readRow eq).trans
  simp [InstalledRoot.src,LegalSeats.source,LegalSeats.sourceOrder,readRow,key,descriptor,
        RootPlacement.upper,slot,source_first]

theorem by_owner (s r : OriginalPorts.Slot) (side : Bool) (v : V)
    (perms : InstalledRoot.Shuffle RepairedForms.codec f k t) (same : RepairedForms.owner s=RepairedForms.owner r) :
    original RepairedForms.codec d perms ((side,v),OriginalPorts.labels s)=
    original RepairedForms.codec d perms ((side,v),OriginalPorts.labels r) := by
  rw [original_reads,original_reads]
  exact congrArg₂ full (funext (fun _ => RepairedForms.shared_row side side s r _ same))
    (funext (fun _ => RepairedForms.shared_row side side s r _ same))

end ElevenTwenty.GuardedRows
#print axioms ElevenTwenty.GuardedRows.core
#print axioms ElevenTwenty.GuardedRows.original_reads
#print axioms ElevenTwenty.GuardedRows.by_owner
