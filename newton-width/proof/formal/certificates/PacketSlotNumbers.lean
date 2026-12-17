import certificates.OccupiedPacketNames

namespace ElevenTwenty.PacketSlotNumbers
open AmbientPackets OccupiedPacketNames PacketRecords OccupiedPorts
open scoped Classical
variable {f k t : ℕ} (e : Codec)

theorem evenSlot (j : Fin (256*PacketColumns.R k t)) (i : Fin (k+(t+8)+2)) :
    slot j i=(2*j.val).testBit i.val := by
  refine Fin.cases ?_ (fun v => ?_) i
  · simp [slot,Nat.testBit_zero]
  · rw [Fin.val_succ,Nat.testBit_succ,show 2*j.val/2=j.val by omega]
    refine Fin.cases ?_ (fun v => ?_) v
    · rfl
    · simp only [slot,Fin.cons_succ]
      refine Fin.addCases (fun w => ?_) (fun w => ?_) v
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]; rfl

private theorem swap (r c : Fin 64) (tag : Bool) :
    (one ((c,r),tag)).1=(one ((r,c),tag)).1 ∧
      (one ((c,r),tag)).2=(if r=c then (one ((r,c),tag)).2 else !(one ((r,c),tag)).2) := by
  rcases lt_trichotomy r c with lt|eq|gt
  · simp [one,digit,lt.le,lt.ne,lt.ne',lt,not_lt_of_gt lt]
  · subst c; simp
  · simp [one,digit,gt.le,gt.ne,gt.ne',gt,not_lt_of_gt gt]

theorem exchange {a b : ℕ} (p : StockInstallation.Stock a b) :
    let q := GuardedPorts.partner a b p
    (layout _ _ q).1=(layout _ _ p).1 ∧
      ∀ i,(layout _ _ q).2 i=if i.val<2 ∧ p.2.1 i≠p.1 i then !(layout _ _ p).2 i else (layout _ _ p).2 i := by
  intro q
  let spare := (StockAddress.normal a b p).2.2.2
  have cells (i : Fin (a+1)) :
      (one ((q.2.1 i,q.1 i),spare i)).1=(one ((p.2.1 i,p.1 i),spare i)).1 ∧
      (one ((q.2.1 i,q.1 i),spare i)).2=if i.val<2 ∧ p.2.1 i≠p.1 i
        then !(one ((p.2.1 i,p.1 i),spare i)).2 else (one ((p.2.1 i,p.1 i),spare i)).2 := by
    have h := GuardedPorts.address p i
    change (q.1 i,q.2.1 i)=_ at h
    by_cases guard : i.val<2
    · rw [ite_eq_left guard] at h
      rw [show q.1 i=p.2.1 i from congrArg Prod.fst h,show q.2.1 i=p.1 i from congrArg Prod.snd h]
      simpa [guard,ite_not] using swap (p.2.1 i) (p.1 i) (spare i)
    · rw [ite_eq_right guard] at h
      rw [show q.1 i=p.1 i from congrArg Prod.fst h,show q.2.1 i=p.2.1 i from congrArg Prod.snd h]
      simp [guard]
  have copy := GuardedPorts.copy_code p
  constructor
  · apply Prod.ext
    · funext i
      change (one ((q.2.1 i,q.1 i),(StockAddress.normal a b q).2.2.2 i)).1=_
      rw [show (StockAddress.normal a b q).2.2=(StockAddress.normal a b p).2.2 from copy]
      exact (cells i).1
    · exact congrArg Prod.fst copy
  · intro i
    change (one ((q.2.1 i,q.1 i),(StockAddress.normal a b q).2.2.2 i)).2=_
    rw [show (StockAddress.normal a b q).2.2=(StockAddress.normal a b p).2.2 from copy]
    exact (cells i).2

/-- For every designated odd half-index, the attached group-63 row
    reads integer position 2*j-1 in exactly the same packet. -/
theorem rowSlot (l : Fin 32) (q : Pkt (f:=f) (k:=k) (t:=t) e) (j : Fin (256*PacketColumns.R k t))
    (odd : j.val%2=1) : let row := GuardedPorts.rows e (l,q,j)
    (layout _ _ row).1=key e l q ∧ ∀ i,(layout _ _ row).2 i=(2*j.val-1).testBit i.val := by
  intro row
  let p := tile e (l,q,j)
  obtain ⟨name,sw⟩ := exchange p
  have packed := OccupiedPacketNames.address e l q j
  refine ⟨name.trans (congrArg Prod.fst packed),fun i => ?_⟩
  change (layout _ _ (GuardedPorts.partner _ _ p)).2 i=_
  rw [sw,show (layout _ _ p).2=slot j from congrArg Prod.snd packed,evenSlot]
  have oddForm : j.val=2*(j.val/2)+1 := by omega
  have diff : 2*j.val-1=2*(2*(j.val/2))+1 := by omega
  refine Fin.cases ?_ (fun i => ?_) i
  · change (if 0<2 ∧ (0:Fin 64)≠63 then !(2*j.val).testBit 0 else (2*j.val).testBit 0)=_
    simp [diff,Nat.testBit_zero]
  refine Fin.cases ?_ (fun w => ?_) i
  · let flag := (bits k t j).1
    have ne : p.2.1 (Fin.succ 0)≠p.1 (Fin.succ 0) := by
      change (if flag then (1:Fin 64) else 0)≠(if flag then 0 else 1)
      cases flag <;> decide
    rw [ite_eq_left (And.intro (show (Fin.succ (0 : Fin (k+(t+8)+1))).val<2 from Nat.lt_succ_self 1) ne)]
    change (!(2*j.val).testBit (0+1))=(2*j.val-1).testBit (0+1)
    simp only [Nat.testBit_succ,Nat.testBit_zero]
    have lo : 2*j.val/2=j.val := by omega
    have hi : (2*j.val-1)/2%2=0 := by omega
    simp [lo,odd,hi]
  · have h : ¬w.succ.succ.val<2 := by simp
    rw [ite_eq_right (fun v => h v.1)]
    simp only [Fin.val_succ,Nat.testBit_succ]
    rw [show 2*j.val/2/2=(2*j.val-1)/2/2 by omega]

end ElevenTwenty.PacketSlotNumbers
#print axioms ElevenTwenty.PacketSlotNumbers.evenSlot
#print axioms ElevenTwenty.PacketSlotNumbers.rowSlot
