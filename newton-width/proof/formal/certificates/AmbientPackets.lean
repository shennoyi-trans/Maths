import certificates.GuardedPorts

namespace ElevenTwenty.AmbientPackets
open RootDigits PacketRecords StockAddress ResidualPairs
open scoped Classical

/-- A spare copy bit is present precisely at an unequal pair. -/
abbrev Code := {q : (Fin 64 × Fin 64) × Bool //
  q.1.1≤q.1.2 ∧ (q.1.1=q.1.2 → q.2=false)}

def digit (v : (Fin 64 × Fin 64) × Bool) : Code × Bool :=
  let r := v.1.1
  let c := v.1.2
  (⟨((min r c,max r c),if r=c then false else v.2),min_le_max,
    fun h => by
      change min r c=max r c at h
      have eq : r=c := le_antisymm ((le_max_left r c).trans (h ▸ min_le_right r c))
        ((le_max_right r c).trans (h ▸ min_le_left r c))
      simp [eq]⟩,if r=c then v.2 else decide (c<r))

def unslot (q : Code × Bool) : (Fin 64 × Fin 64) × Bool :=
  let a := q.1.val.1.1
  let b := q.1.val.1.2
  (OrderedStock.ordered a b q.2,if a=b then q.2 else q.1.val.2)

def one : ((Fin 64 × Fin 64) × Bool) ≃ Code × Bool where
  toFun := digit
  invFun := unslot
  left_inv := by
    rintro ⟨⟨r,c⟩,tie⟩
    rcases lt_trichotomy r c with lt|eq|gt
    · simp [digit,unslot,OrderedStock.ordered,lt.ne,lt.le,not_lt_of_gt lt]
    · subst c; cases tie <;> simp [digit,unslot,OrderedStock.ordered]
    · simp [digit,unslot,OrderedStock.ordered,gt.ne,gt.ne',gt.le,gt]
  right_inv := by
    rintro ⟨⟨⟨⟨a,b⟩,tie⟩,hab,he⟩,bit⟩
    change a≤b at hab
    change a=b → tie=false at he
    rcases hab.eq_or_lt with eq|lt
    · subst b; have ht := he rfl; subst tie
      cases bit <;> simp [digit,unslot,OrderedStock.ordered]
    · cases bit <;> simp [digit,unslot,OrderedStock.ordered,lt,lt.le,lt.ne,lt.ne',not_lt_of_gt lt]

abbrev Names (a b : ℕ) := (Fin (a+1) → Code) × (Fin 32 × Fin b)

/-- Every root endpoint has precisely one original packet and slot. -/
noncomputable def layout (a b : ℕ) : StockInstallation.Stock a b ≃ Names a b × ResidualPairs.Bits (a+1) :=
  (normal a b).trans
    { toFun := fun z =>
        let cells := fun i => one ((z.2.1 i,z.1 i),z.2.2.2 i)
        ((fun i => (cells i).1,z.2.2.1),fun i => (cells i).2)
      invFun := fun q =>
        let cells := fun i => one.symm (q.1.1 i,q.2 i)
        (fun i => (cells i).1.2,(fun i => (cells i).1.1),q.1.2,fun i => (cells i).2)
      left_inv := by rintro ⟨c,r,n,t⟩; simp
      right_inv := by rintro ⟨⟨v,n⟩,t⟩; simp }

/-- Varying an address bit in a role packet changes only the slot. This
    includes equal digits, whose orientation is supplied by the spare bit. -/
theorem emit_slot (e : Codec) (p : LegalSeats.Tag) (x : Digit) (z : Bool) :
    let atBit := fun b => let d := emit e p x b; one (d.1,d.2.2)
    (atBit z).1=(atBit false).1 ∧ (atBit z).2=z := by
  intro atBit
  obtain ⟨v,t⟩ := x
  dsimp only [atBit,one,Equiv.coe_fn_mk]
  unfold emit
  obtain ⟨⟨a,b⟩,extra⟩ := e p v
  rcases lt_trichotomy a b with lt|eq|gt
  · cases z <;> simp [digit,OrderedStock.ordered,lt,lt.le,lt.ne,lt.ne',not_lt_of_gt lt]
  · subst b; cases z <;> simp [digit,OrderedStock.ordered]
  · cases z <;> simp [digit,OrderedStock.ordered,gt,gt.le,gt.ne,gt.ne',not_lt_of_gt gt]

end ElevenTwenty.AmbientPackets
#print axioms ElevenTwenty.AmbientPackets.layout
#print axioms ElevenTwenty.AmbientPackets.emit_slot
