import certificates.RootPlacement
import certificates.OrderedStock

namespace ElevenTwenty.PacketRecords
open RootDigits SlotExchange
open LegalSeats (Tag)
open scoped Classical

/-- At each role the third coordinate indexes the seeds having the
    specified ordered pair of physical labels. -/
abbrev Codec := Tag → Seed ≃ (Label × Label) × Label
variable (e : Codec)
def row (p : Tag) (x : Seed) := (e p x).1.1
def col (p : Tag) (x : Seed) := (e p x).1.2
abbrev Out := (Label × Label) × Label × Bool

def emit (p : Tag) (x : Digit) (bit : Bool) : Out :=
  let v := e p x.1
  (OrderedStock.ordered (min v.1.1 v.1.2) (max v.1.1 v.1.2) bit,
   v.2, if v.1.1=v.1.2 then bit else x.2)

def restore (p : Tag) (orientation : Bool) (y : Out) : Digit × Bool :=
  let r := y.1.1
  let c := y.1.2
  (((e p).symm (OrderedStock.ordered (min r c) (max r c) orientation,y.2.1),
      if r=c then orientation else y.2.2),
    if r=c then y.2.2 else decide (c<r))

theorem restore_emit (p : Tag) (x : Digit) (b : Bool) :
    restore e p (orientation (row e) (col e) p x) (emit e p x b)=(x,b) := by
  rcases x with ⟨z,t⟩
  obtain ⟨⟨⟨r,c⟩,u⟩,rfl⟩ := (e p).symm.surjective z
  rcases lt_trichotomy r c with lt|eq|gt
  · cases b <;> simp [restore,emit,orientation,row,col,OrderedStock.ordered,
      lt.ne,Ne.symm lt.ne,lt,not_lt_of_gt lt,min_eq_left lt.le,min_eq_right lt.le,
      max_eq_left lt.le,max_eq_right lt.le]
  · subst c; cases b <;> cases t <;> simp [restore,emit,orientation,row,col,OrderedStock.ordered]
  · cases b <;> simp [restore,emit,orientation,row,col,OrderedStock.ordered,
      gt.ne,Ne.symm gt.ne,gt,not_lt_of_gt gt,min_eq_left gt.le,min_eq_right gt.le,
      max_eq_left gt.le,max_eq_right gt.le]

abbrev Packet (f k h : ℕ) := RootPlacement.Packet (row e) (col e) f k h
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Record (f k h : ℕ) := Tag × Fin (2^f) × Word h × (Fin k → Out) × (Fin h → Out)
variable {f k h : ℕ}

def emitAll (z : Packet e f k h × Word k × Word h) : Record f k h :=
  let q := z.1.val
  (q.1,q.2.1.1,fun i => orientation (row e) (col e) q.1 (q.2.1.2 i),
   fun i => emit e q.1 (q.2.2 i) (z.2.1 i),
   fun i => emit e q.1 (q.2.1.2 i) (z.2.2 i))

def decode (y : Record f k h) :
    Source Tag (RootPlacement.UpperData f h) Seed k × Word k × Word h :=
  let low := fun i => restore e y.1 false (y.2.2.2.1 i)
  let high := fun i => restore e y.1 (y.2.2.1 i) (y.2.2.2.2 i)
  ((y.1,(y.2.1,fun i => (high i).1),fun i => (low i).1),
    fun i => (low i).2, fun i => (high i).2)

theorem decode_emitAll (z : Packet e f k h × Word k × Word h) :
    decode e (emitAll e z)=(z.1.val,z.2) := by
  rcases z with ⟨⟨q,canon⟩,lo,hi⟩
  have low (i : Fin k) : restore e q.1 false (emit e q.1 (q.2.2 i) (lo i))=(q.2.2 i,lo i) := by
    have eq := restore_emit e q.1 (q.2.2 i) (lo i)
    rw [show orientation (row e) (col e) q.1 (q.2.2 i)=false from congrFun canon i] at eq
    exact eq
  simp [emitAll,decode,low,restore_emit]

def records : (Packet e f k h × Word k × Word h) ↪ Record f k h where
  toFun := emitAll e
  inj' x y eq := by
    have v := (decode_emitAll e x).symm.trans ((congrArg (decode e) eq).trans (decode_emitAll e y))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst v)) (congrArg (fun z => z.2) v)

end ElevenTwenty.PacketRecords
#print axioms ElevenTwenty.PacketRecords.restore_emit
#print axioms ElevenTwenty.PacketRecords.records
