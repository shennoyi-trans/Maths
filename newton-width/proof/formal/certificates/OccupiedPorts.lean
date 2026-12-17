import certificates.StockAddress
import certificates.PhysicalStock

namespace ElevenTwenty.OccupiedPorts
open RootDigits PacketRecords PacketColumns MatchedAssignments
open scoped Classical
variable (e : Codec) {f k t : ℕ}
abbrev Q := Packet e f k (t+8)

theorem size (k t : ℕ) : 256*R k t=2^(k+(t+8)+1) := by
  change 2^8*2^(k+1+t)=_
  rw [← pow_add,show 8+(k+1+t)=k+(t+8)+1 by omega]

noncomputable def bits (k t : ℕ) : Fin (256*R k t) ≃ Bool × Word k × Word (t+8) :=
  ((finCongr (size k t)).trans (SlotExchange.word _)).trans
    ((Fin.consEquiv (fun _ => Bool)).symm.trans (Equiv.prodCongr (Equiv.refl _) (StockAddress.split k (t+8) Bool)))

noncomputable def tile : (Fin 32 × Address (Q (f:=f) (k:=k) (t:=t) e) k t) ↪
    StockAddress.State f k (t+8) where
  toFun z :=
    let s := bits k t z.2.2
    StockAddress.place (z.1,s.1,records e (z.2.1,s.2))
  inj' := by
    rintro ⟨l,q,j⟩ ⟨l',q',j'⟩ he
    have eq := StockAddress.place.injective he
    have lane := congrArg Prod.fst eq
    have firstBit := congrArg (fun x => x.2.1) eq
    have eqRecords := (records e).injective (congrArg (fun x => x.2.2) eq)
    have pkt := congrArg Prod.fst eqRecords
    have slot := (bits k t).injective (Prod.ext firstBit (congrArg (fun x => x.2) eqRecords))
    exact Prod.ext lane (Prod.ext pkt slot)

theorem tile_lane (l : Fin 32) (a : Address (Q (f:=f) e) k t) :
    (ResidualPairs.code (tile e (l,a)).1 (tile e (l,a)).2).2.1=l :=
  StockAddress.lane _

theorem tile_label (l m : Fin 32) (a : Address (Q (f:=f) e) k t) :
    (tile e (l,a)).1=(tile e (m,a)).1 := rfl

variable {V : Type} (seat : Seats (Gadget V) (Q (f:=f) (t:=t) e) k)
  (win : Q (f:=f) (k:=k) (t:=t) e → ℕ)
  (fits : ∀ s : Q e × Fin (K k),PacketColumns.row win s<256*R k t)
  (matching : Fin 3 → Equiv.Perm V)

noncomputable def ports : PhysicalStock.Ends (t:=t) seat win ↪ StockAddress.State f k (t+8) :=
  Function.Embedding.trans
    {toFun := Sum.elim (fun a => ((0:Fin 32),a)) (fun i => ((1:Fin 32),idleAddress seat win fits i))
     inj' := by
       rintro (a|i) (a'|i') h
       · exact congrArg Sum.inl (congrArg Prod.snd h)
       · exact False.elim ((by decide : (0:Fin 32)≠1) (congrArg Prod.fst h))
       · exact False.elim ((by decide : (1:Fin 32)≠0) (congrArg Prod.fst h))
       · exact congrArg Sum.inr (idle_injective seat win fits (congrArg Prod.snd h))}
    (tile e)

theorem outside (p : PhysicalStock.Ends (t:=t) seat win) :
    (ResidualPairs.code (ports e seat win fits p).1 (ports e seat win fits p).2).1≠63 := by
  cases p <;> exact (by decide : (0:Fin 64)≠63)

theorem lanes (p : PhysicalStock.Ends (t:=t) seat win) :
    (ResidualPairs.code (ports e seat win fits p).1 (ports e seat win fits p).2).2.1.val<2 := by
  cases p with
  | inl a => exact (congrArg Fin.val (tile_lane e 0 a)).trans_lt (by decide)
  | inr i => exact (congrArg Fin.val (tile_lane e 1 (idleAddress seat win fits i))).trans_lt (by decide)

def same (z : Column V (Background (t:=t) seat win)) : Prop :=
  (ports e seat win fits (wiring seat win fits matching (z,true))).1=
  (ports e seat win fits (wiring seat win fits matching (z,false))).1

theorem idle_same (i : Idle V (Background (t:=t) seat win)) :
    same e seat win fits matching (.inr (.inr i)) := by
  unfold same
  rw [(same_slot seat win fits matching i).1,(same_slot seat win fits matching i).2]
  rfl

noncomputable def placement
    (internal : ∀ i,same e seat win fits matching (.inl i))
    (edges : ∀ i,same e seat win fits matching (.inr (.inl i))) :
    StockInstallation.Placed (Column V (Background (t:=t) seat win)) (k+(t+8)+1)
      (RootPairing.laneSize f k (t+8)) :=
  StockInstallation.ofPorts (wiring seat win fits matching) (ports e seat win fits)
    (fun z b => by
      cases b with
      | false => rfl
      | true =>
        rcases z with i|i|i
        · exact internal i
        · exact edges i
        · exact idle_same e seat win fits matching i)
    (outside e seat win fits) (lanes e seat win fits)

end ElevenTwenty.OccupiedPorts
#print axioms ElevenTwenty.OccupiedPorts.tile
#print axioms ElevenTwenty.OccupiedPorts.ports
#print axioms ElevenTwenty.OccupiedPorts.outside
#print axioms ElevenTwenty.OccupiedPorts.lanes
#print axioms ElevenTwenty.OccupiedPorts.idle_same
#print axioms ElevenTwenty.OccupiedPorts.placement
