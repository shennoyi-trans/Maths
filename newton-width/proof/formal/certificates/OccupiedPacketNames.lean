import certificates.AmbientPackets

namespace ElevenTwenty.OccupiedPacketNames
open PacketRecords OccupiedPorts AmbientPackets RootDigits
open scoped Classical
variable {f k t : ℕ} (e : Codec)

abbrev Pkt := OccupiedPorts.Q (f:=f) (k:=k) (t:=t) e
abbrev Name := Names (k+(t+8)+1) (RootPairing.laneSize f k (t+8))

private def cell (p : LegalSeats.Tag) (x : Digit) (b : Bool) :=
  let d := emit e p x b
  one (d.1,d.2.2)

noncomputable def key (l : Fin 32) (q : Pkt (f:=f) (k:=k) (t:=t) e) : Name (f:=f) (k:=k) (t:=t) :=
  let tag := StockAddress.tagParts q.val.1
  let lo := q.val.2.2
  let hi := q.val.2.1.2
  let p := q.val.1
  (Fin.cons (one (((0:Fin 64),63),tag.2.1)).1 (Fin.cons (one (((0:Fin 64),1),tag.2.2)).1
    (Fin.append (fun i => (cell e p (lo i) false).1) (fun i => (cell e p (hi i) false).1))),
   l,StockAddress.base f k (t+8) (tag.1,fun i => SlotExchange.orientation (PacketRecords.row e) (col e) p (hi i),
     q.val.2.1.1,Fin.append (fun i => (e p (lo i).1).2) (fun i => (e p (hi i).1).2)))

noncomputable def slot (j : Fin (256*PacketColumns.R k t)) : ResidualPairs.Bits (k+(t+8)+2) :=
  let s := bits k t j
  Fin.cons false (Fin.cons s.1 (Fin.append s.2.1 s.2.2))

private theorem join {X : Type} {h : ℕ} (x : Fin k → X) (y : Fin h → X) :
    (StockAddress.split k h X).symm (x,y)=Fin.append x y := by
  funext i
  refine Fin.addCases (fun z => ?_) (fun z => ?_) i
  · change Sum.elim x y (finSumFinEquiv.symm (Fin.castAdd h z))=_
    rw [finSumFinEquiv_symm_apply_castAdd,Fin.append_left]; rfl
  · change Sum.elim x y (finSumFinEquiv.symm (Fin.natAdd k z))=_
    rw [finSumFinEquiv_symm_apply_natAdd,Fin.append_right]; rfl

theorem address (l : Fin 32) (q : Pkt (f:=f) (k:=k) (t:=t) e) (j : Fin (256*PacketColumns.R k t)) :
    layout _ _ (tile e (l,q,j))=(key e l q,slot j) := by
  let s := bits k t j
  let z := records e (q,s.2)
  let a := StockAddress.pack (l,s.1,StockAddress.joinRec z)
  have read : (StockAddress.normal _ _) (tile e (l,q,j))=a :=
    (StockAddress.normal _ _).apply_symm_apply _
  change ((fun i => (one (((StockAddress.normal _ _ (tile e (l,q,j))).2.1 i,
      (StockAddress.normal _ _ (tile e (l,q,j))).1 i),(StockAddress.normal _ _ (tile e (l,q,j))).2.2.2 i)).1,
      (StockAddress.normal _ _ (tile e (l,q,j))).2.2.1),
      fun i => (one (((StockAddress.normal _ _ (tile e (l,q,j))).2.1 i,
      (StockAddress.normal _ _ (tile e (l,q,j))).1 i),(StockAddress.normal _ _ (tile e (l,q,j))).2.2.2 i)).2)=_
  rw [read]
  let p := q.val.1
  let low := fun i => emit e p (q.val.2.2 i) (s.2.1 i)
  let high := fun i => emit e p (q.val.2.1.2 i) (s.2.2 i)
  have merged : (StockAddress.joinRec z).2.2.2=Fin.append low high := join low high
  apply Prod.ext
  · apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      refine Fin.cases ?_ (fun i => ?_) i
      · change (one ((if s.1 then 1 else 0,if s.1 then 0 else 1),_)).1=_
        cases s.1 <;> rfl
      · simp only [a,StockAddress.pack,merged,key,Fin.cons_succ]
        refine Fin.addCases (fun v => ?_) (fun v => ?_) i
        · simp only [Fin.append_left]
          exact (emit_slot e _ _ _).1
        · simp only [Fin.append_right]
          exact (emit_slot e _ _ _).1
    · apply Prod.ext
      · rfl
      apply congrArg (StockAddress.base f k (t+8))
      apply Prod.ext
      · rfl
      apply Prod.ext
      · rfl
      apply Prod.ext
      · rfl
      funext i
      change ((StockAddress.joinRec z).2.2.2 i).2.1=Fin.append
        (fun v => (e p (q.val.2.2 v).1).2) (fun v => (e p (q.val.2.1.2 v).1).2) i
      rw [merged]
      refine Fin.addCases (fun v => ?_) (fun v => ?_) i
      · rw [Fin.append_left,Fin.append_left]; rfl
      · rw [Fin.append_right,Fin.append_right]; rfl
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · change (one ((if s.1 then 1 else 0,if s.1 then 0 else 1),_)).2=s.1
      cases s.1 <;> rfl
    · simp only [a,StockAddress.pack,merged,slot,Fin.cons_succ]
      refine Fin.addCases (fun v => ?_) (fun v => ?_) i
      · simp only [Fin.append_left]
        exact (emit_slot e _ _ _).2
      · simp only [Fin.append_right]
        exact (emit_slot e _ _ _).2

theorem distinct : Function.Injective (fun x : Fin 32 × Pkt (f:=f) (k:=k) (t:=t) e => key e x.1 x.2) := by
  rintro ⟨l,q⟩ ⟨l',q'⟩ eq
  let j : Fin (256*PacketColumns.R k t) := ⟨0,by unfold PacketColumns.R; positivity⟩
  have same := ((layout _ _).injective ((address e l q j).trans
    ((congrArg (fun v => (v,slot j)) eq).trans (address e l' q' j).symm)))
  exact congrArg (fun v => (v.1,v.2.1)) ((tile e).injective same)

end ElevenTwenty.OccupiedPacketNames
#print axioms ElevenTwenty.OccupiedPacketNames.address
#print axioms ElevenTwenty.OccupiedPacketNames.distinct
