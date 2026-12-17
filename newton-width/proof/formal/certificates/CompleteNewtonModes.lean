import certificates.OccupiedPacketNames
import certificates.RepairedRank

namespace ElevenTwenty.CompleteNewtonModes
open AmbientPackets OccupiedPacketNames PacketColumns PacketRecords
open scoped Classical
variable {f k t : ℕ}
local notation "codec" => RepairedForms.codec
abbrev CrossingPacket (f k t : ℕ) := {q : Name (f:=f) (k:=k) (t:=t) //
  (q.1 0).val.1.1<(q.1 0).val.1.2}
/-- Root parameter i=0. Each unequal first pair has two source tiles.
    Newton interpolation on a half-grid of length N uses exactly degrees <N. -/
abbrev Mode (f k t : ℕ) := CrossingPacket f k t × Bool × Fin (256*R k t)

def source (z : Mode f k t) : Fin 64 :=
  if z.2.1 then (z.1.val.1 0).val.1.1 else (z.1.val.1 0).val.1.2
def target (z : Mode f k t) : Fin 64 :=
  if z.2.1 then (z.1.val.1 0).val.1.2 else (z.1.val.1 0).val.1.1

private theorem degree (d : Fin (K k)) : 2*d.val<256*R k t := by
  have h := d.isLt
  have ht : 0<2^t := Nat.two_pow_pos _
  unfold K at h
  unfold R
  rw [pow_add,pow_succ]
  nlinarith [Nat.mul_le_mul_left (2^k*2) ht]

noncomputable def selected : (Fin (K k) × RepairedRank.tiles f k t) ↪ Mode f k t where
  toFun v := (⟨key codec 0 v.2.val,show (0:Fin 64)<63 from by decide⟩,false,⟨2*v.1.val,degree v.1⟩)
  inj' := by
    rintro ⟨d,q⟩ ⟨d',q'⟩ eq
    have hd := congrArg (fun z : Mode f k t => z.2.2.val) eq
    change 2*d.val=2*d'.val at hd
    have hp := congrArg (fun z : Mode f k t => z.1.val) eq
    have hx : ((0:Fin 32),q.val)=(0,q'.val) := distinct (f:=f) (k:=k) (t:=t) codec hp
    have same : d=d' := Fin.ext (by omega)
    exact Prod.ext same (Subtype.ext (congrArg Prod.snd hx))

theorem groups (v : Fin (K k) × RepairedRank.tiles f k t) :
    source (selected v)=63 ∧ target (selected v)=0 := by constructor <;> rfl

noncomputable def position (bit : Bool) (j : Fin (256*R k t)) : ResidualPairs.Bits (k+(t+8)+2) :=
  Fin.cons bit (fun i => slot j i.succ)

abbrev Stock (f k t : ℕ) := StockAddress.State f k (t+8)
noncomputable def form {S : Type} [CommSemiring S] (X : Stock f k t → S) (z : Mode f k t) : S :=
  ∑ j : Fin (256*R k t),(j.val.choose z.2.2.val:S)*
    X ((layout _ _).symm (z.1.val,position z.2.1 j))

/-- For the selected tile the full-inventory Newton form reads exactly
    the actual installed endpoints; no phantom column or duplicated slot. -/
theorem selected_form {S : Type} [CommSemiring S] (X : Stock f k t → S)
    (v : Fin (K k) × RepairedRank.tiles f k t) :
    form X (selected v)=∑ j : Fin (256*R k t),(j.val.choose (2*v.1.val):S)*
      X (OccupiedPorts.tile codec (0,v.2.val,j)) := by
  apply Finset.sum_congr rfl
  intro j _
  have same : position false j=slot j := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  have pr := OccupiedPacketNames.address codec 0 v.2.val j
  change (j.val.choose (2*v.1.val):S)*X ((layout _ _).symm (key codec 0 v.2.val,position false j))=_
  rw [same,←pr,Equiv.symm_apply_apply]

end ElevenTwenty.CompleteNewtonModes
#print axioms ElevenTwenty.CompleteNewtonModes.selected
#print axioms ElevenTwenty.CompleteNewtonModes.selected_form
