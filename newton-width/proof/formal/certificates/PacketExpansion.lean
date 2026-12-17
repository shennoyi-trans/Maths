import certificates.StockRowKernel
import certificates.EveryNewtonWeight

namespace ElevenTwenty.PacketExpansion
open StockRowKernel AmbientPackets CompleteNewtonModes PacketColumns
open scoped Classical
variable {f k t : ℕ}
local notation "N" => 256*R k t
local notation "e" => (k+1+t)
local notation "L" => CauchyReference.size e

theorem rowGroup (p : Stock f k t) : p.2.1 0=
    if (layout _ _ p).2 0 then ((name p).1 0).val.1.2 else ((name p).1 0).val.1.1 := by
  obtain ⟨⟨q,b⟩,rfl⟩ := (layout _ _).symm.surjective p
  unfold name
  rw [Equiv.apply_symm_apply]
  change (AmbientPackets.unslot (q.1 0,b 0)).1.1=
    if b 0 then (q.1 0).val.1.2 else (q.1 0).val.1.1
  cases h : b 0 <;> rfl

theorem parity (p : Stock f k t) : (atRow p).val.testBit 0=(layout _ _ p).2 0 := by
  exact congrFun ((SlotExchange.word _).apply_symm_apply (layout _ _ p).2) 0

theorem incoming_bit (p : Stock f k t) (g : p.2.1 0=63) (z : Mode f k t)
    (same : z.1.val=name p) (dst : target z=63) : (atRow p).val.testBit 0=z.2.1 := by
  rw [parity]
  have hr := (rowGroup p).symm.trans g
  rw [←same] at hr
  have lt := z.1.property
  unfold target at dst
  cases hb : (layout _ _ p).2 0 <;> cases hz : z.2.1 <;> simp_all

/-- Every crossing coefficient in the concrete row polynomial is the
    Newton coefficient for the original Cauchy row on that half-grid. -/
theorem expansion (p : Stock f k t) (g : p.2.1 0=63) (pkt : CrossingPacket f k t) (b : Bool)
    (same : pkt.val=name p) (dest : (if b then (pkt.val.1 0).val.1.2 else (pkt.val.1 0).val.1.1)=63)
    (j : Fin N) :
    (FullRootKernel.entry₂ e (atRow p) (idx b j)).val=
      ∑ d : Fin (j.val+1),(j.val.choose d.val:ℚ)*
        (StockRowKernel.incoming p (pkt,b,⟨d.val,by have := d.isLt; have := j.isLt; omega⟩)).val := by
  let y : ℤ := if b then 1 else 0
  let x : ℤ := (atRow p).val
  let q := (x-y)/2
  have parity := incoming_bit p g (pkt,b,j) same dest
  have eq : x-y=2*q := by
    dsimp only [q,x,y]
    cases b <;> simp [Nat.testBit_zero] at parity ⊢ <;> omega
  have source := FullRootKernel.crossing e x y q eq j.val
  rw [←Fin.sum_univ_eq_sum_range] at source
  calc
    _ = CrossingRowRead.read e x y j.val := by
      change CrossingRowRead.read e x (idx b j).val 0=_
      unfold CrossingRowRead.read
      dsimp [idx,y]
      cases b <;> push_cast <;> ring_nf
    _ = _ := source.trans (Finset.sum_congr rfl (fun d _ => by
      unfold StockRowKernel.incoming
      rw [ite_eq_left ⟨same,dest⟩]))

end ElevenTwenty.PacketExpansion
#print axioms ElevenTwenty.PacketExpansion.expansion
