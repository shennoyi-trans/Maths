import certificates.OccupiedPorts

namespace ElevenTwenty.CoreStockLabels
open RootDigits PacketRecords PacketColumns SlotExchange MatchedAssignments
open LegalSeats (Tag)
open scoped Classical

variable (e : Codec) {f k t : ℕ}
abbrev Key (k h : ℕ) := LegalSeats.Key Label (RootPlacement.UpperKey h) k

def pick (v : Label × Label) (b : Bool) := (OrderedStock.ordered v.1 v.2 b).2
def full {k h : ℕ} (lo : Fin k → Label) (hi : Fin h → Label) : ResidualPairs.Word (k+h+2) :=
  Fin.cons 63 (Fin.cons 0 (Fin.append lo hi))
noncomputable def readKey {k h : ℕ} (z : Key k h) :=
  full (fun i => pick (z.1.2.2 i) (word k z.2 i))
       (fun i => pick (z.1.2.1.1 i) (word h z.1.2.1.2 i))

def srcLabel {h : ℕ} (s : Source Tag (RootPlacement.UpperData f h) Seed k) :=
  full (fun i => col e s.1 (s.2.2 i).1) (fun i => col e s.1 (s.2.1.2 i).1)

private theorem pick_source (p : Tag) (x : Digit) :
    pick (pair (PacketRecords.row e) (col e) p x) (orientation (PacketRecords.row e) (col e) p x)=col e p x.1 := by
  have eq := congrArg Prod.snd (RootPlacement.decoded_pair (PacketRecords.row e) (col e) p x)
  cases hb : orientation (PacketRecords.row e) (col e) p x <;> simpa [pick,OrderedStock.ordered,hb] using eq

theorem source {h : ℕ} (s : Source Tag (RootPlacement.UpperData f h) Seed k) :
    readKey (key (PacketRecords.row e) (col e) (RootPlacement.upper (PacketRecords.row e) (col e)) s)=
    srcLabel e s := by
  simp [readKey,key,descriptor,RootPlacement.upper,slot,srcLabel,pick_source]

private theorem splitL {X : Type} (l : Fin k → X) {h : ℕ} (u : Fin h → X) (i : Fin k) :
    (StockAddress.split k h X).symm (l,u) (Fin.castAdd h i)=l i := by
  change Sum.elim l u (finSumFinEquiv.symm (Fin.castAdd h i))=_
  rw [finSumFinEquiv_symm_apply_castAdd]; rfl

private theorem splitR {X : Type} (l : Fin k → X) {h : ℕ} (u : Fin h → X) (i : Fin h) :
    (StockAddress.split k h X).symm (l,u) (Fin.natAdd k i)=u i := by
  change Sum.elim l u (finSumFinEquiv.symm (Fin.natAdd k i))=_
  rw [finSumFinEquiv_symm_apply_natAdd]; rfl

theorem core_bits (z : Fin (256*R k t)) (w : Fin (2^(t+8))) (j : Fin (K k))
    (eq : z.val=2*(w.val*K k+j.val)+1) :
    OccupiedPorts.bits k t z=(true,word k j,word (t+8) w) := by
  refine Prod.ext ?_ (Prod.ext (funext (fun i => ?_)) (funext (fun i => ?_)))
  · change z.val.testBit 0=true
    rw [Nat.testBit_zero,eq]; simp
  · change z.val.testBit (i.val+1)=j.val.testBit i.val
    rw [Nat.testBit_succ,eq,show (2*(w.val*K k+j.val)+1)/2=w.val*K k+j.val by omega,
      Nat.mul_comm w.val, Nat.testBit_two_pow_mul_add w.val (i:=k) j.isLt i.val]
    simp [i.isLt]
  · change z.val.testBit ((k+i.val)+1)=w.val.testBit i.val
    rw [Nat.testBit_succ,eq,show (2*(w.val*K k+j.val)+1)/2=w.val*K k+j.val by omega,
      Nat.mul_comm w.val, Nat.testBit_two_pow_mul_add w.val (i:=k) j.isLt (k+i.val)]
    simp

abbrev Q := OccupiedPorts.Q (f:=f) (k:=k) (t:=t) e
noncomputable abbrev win := RootPlacement.window (f:=f) (k:=k) (h:=t+8) (PacketRecords.row e) (col e)
noncomputable abbrev dest := destKey (k:=k) (U:=RootPlacement.UpperData f (t+8))
  (PacketRecords.row e) (col e) (RootPlacement.upper (PacketRecords.row e) (col e))

theorem tile_core (q : Q (f:=f) (t:=t) (k:=k) e) (z : Fin (256*R k t)) (j : Fin (K k))
    (eq : z.val=PacketColumns.row (win e) (q,j)) :
    (OccupiedPorts.tile e (0,q,z)).1=readKey (dest e (q,j)) := by
  let w := (RootPlacement.upper (PacketRecords.row e) (col e) q.val.1 q.val.2.1).2
  have eb := core_bits z w j eq
  let s := OccupiedPorts.bits k t z
  apply congrArg (Fin.cons (α:=fun _ => Label) (63:Label))
  apply congrArg₂ (Fin.cons (α:=fun _ => Label))
  · exact congrArg (fun bit : Bool => if bit then (0:Label) else 1) (congrArg Prod.fst eb)
  · apply funext
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · change ((StockAddress.split k (t+8) Out).symm (_,_) (Fin.castAdd _ i)).1.2=_
      rw [splitL,Fin.append_left]
      change (emit e q.val.1 (q.val.2.2 i) (s.2.1 i)).1.2=_
      exact congrArg (fun v : Word k => (emit e q.val.1 (q.val.2.2 i) (v i)).1.2)
        (congrArg (fun v => v.2.1) eb)
    · change ((StockAddress.split k (t+8) Out).symm (_,_) (Fin.natAdd _ i)).1.2=_
      rw [splitR,Fin.append_right]
      change (emit e q.val.1 (q.val.2.1.2 i) (s.2.2 i)).1.2=_
      exact congrArg (fun v : Word (t+8) => (emit e q.val.1 (q.val.2.1.2 i) (v i)).1.2)
        (congrArg (fun v => v.2.2) eb)

variable {V : Type} (seat : Seats (Gadget V) (Q (f:=f) (t:=t) e) k)
abbrev fit := RootPlacement.fits (f:=f) (k:=k) (t:=t) (PacketRecords.row e) (col e)

theorem installed_core (p : Gadget V × Fin 140) :
    (OccupiedPorts.tile e (0,inventory seat (win e) (fit e) (.inl p))).1=readKey (dest e (seat p)) := by
  exact tile_core e (seat p).1 _ (seat p).2 (core_address seat (win e) (fit e) p)

end ElevenTwenty.CoreStockLabels
#print axioms ElevenTwenty.CoreStockLabels.source
#print axioms ElevenTwenty.CoreStockLabels.core_bits
#print axioms ElevenTwenty.CoreStockLabels.installed_core
